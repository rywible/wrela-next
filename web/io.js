// Lazy-loaded browser storage (OPFS with IndexedDB fallback) and networking (WebTransport
// bidirectional stream with WebSocket fallback), imported on demand by `web/host.ts`.

export class WrelaStorage {
  constructor() {
    this.rootPromise = null;
    this.idbPromise = null;
  }

  async getOpfs() {
    if (!this.rootPromise) {
      this.rootPromise = (async () => {
        try {
          if (navigator.storage && typeof navigator.storage.getDirectory === "function") {
            return await navigator.storage.getDirectory();
          }
        } catch {
          // Fall back to IndexedDB when OPFS is unavailable (e.g. private browsing).
        }
        return null;
      })();
    }
    return this.rootPromise;
  }

  async getIdb() {
    if (!this.idbPromise) {
      this.idbPromise = new Promise((resolve) => {
        try {
          const req = indexedDB.open("wrela-store-v1", 1);
          req.onupgradeneeded = () => {
            if (!req.result.objectStoreNames.contains("files")) {
              req.result.createObjectStore("files");
            }
          };
          req.onsuccess = () => resolve(req.result);
          req.onerror = () => resolve(null);
        } catch {
          resolve(null);
        }
      });
    }
    return this.idbPromise;
  }

  async read(path) {
    const clean = path.replace(/^\/+/, "");
    const opfs = await this.getOpfs();
    if (opfs) {
      try {
        const parts = clean.split("/").filter(Boolean);
        let dir = opfs;
        for (let i = 0; i < parts.length - 1; i++) dir = await dir.getDirectoryHandle(parts[i]);
        const fh = await dir.getFileHandle(parts[parts.length - 1]);
        return new Uint8Array(await (await fh.getFile()).arrayBuffer());
      } catch {
        return null;
      }
    }
    const db = await this.getIdb();
    if (!db) return null;
    return new Promise((resolve) => {
      const tx = db.transaction("files", "readonly");
      const req = tx.objectStore("files").get(clean);
      req.onsuccess = () => resolve(req.result ? new Uint8Array(req.result) : null);
      req.onerror = () => resolve(null);
    });
  }

  async write(path, bytes) {
    const clean = path.replace(/^\/+/, "");
    const opfs = await this.getOpfs();
    if (opfs) {
      try {
        const parts = clean.split("/").filter(Boolean);
        let dir = opfs;
        for (let i = 0; i < parts.length - 1; i++) {
          dir = await dir.getDirectoryHandle(parts[i], { create: true });
        }
        const fh = await dir.getFileHandle(parts[parts.length - 1], { create: true });
        const w = await fh.createWritable();
        await w.write(bytes);
        await w.close();
        return true;
      } catch {
        // Fall through to IDB fallback.
      }
    }
    const db = await this.getIdb();
    if (!db) return false;
    return new Promise((resolve) => {
      const tx = db.transaction("files", "readwrite");
      tx.objectStore("files").put(bytes.slice(), clean);
      tx.oncomplete = () => resolve(true);
      tx.onerror = () => resolve(false);
    });
  }
}

export class WrelaNet {
  constructor(onMessage, onState) {
    this.nextConn = 1;
    this.conns = new Map();
    this.onMessage = onMessage;
    this.onState = onState;
  }

  async connect(url) {
    const id = this.nextConn++;
    const hasWt = typeof globalThis.WebTransport === "function" && url.startsWith("https://");
    if (hasWt) {
      try {
        const wt = new globalThis.WebTransport(url);
        await wt.ready;
        const stream = await wt.createBidirectionalStream();
        const writer = stream.writable.getWriter();
        const reader = stream.readable.getReader();
        let closed = false;
        this.conns.set(id, {
          kind: "wt",
          send: (d) => {
            if (closed) return false;
            const len = d.byteLength;
            const framed = new Uint8Array(4 + len);
            framed[0] = len & 0xff;
            framed[1] = (len >>> 8) & 0xff;
            framed[2] = (len >>> 16) & 0xff;
            framed[3] = (len >>> 24) & 0xff;
            framed.set(d, 4);
            writer.write(framed).catch(() => { closed = true; });
            return true;
          },
          close: () => {
            closed = true;
            try { writer.close().catch(() => {}); } catch {}
            try { wt.close(); } catch {}
          },
        });
        this.onState(id, true);
        (async () => {
          let buf = new Uint8Array(4096);
          let head = 0;
          let tail = 0;
          try {
            while (true) {
              const { value, done } = await reader.read();
              if (done) break;
              if (value && value.byteLength > 0) {
                const n = value.byteLength;
                const live = tail - head;
                if (live + n > buf.length) {
                  let cap = buf.length * 2;
                  while (cap < live + n) cap *= 2;
                  const next = new Uint8Array(cap);
                  if (live > 0) next.set(buf.subarray(head, tail), 0);
                  buf = next;
                  head = 0;
                  tail = live;
                } else if (tail + n > buf.length) {
                  if (live > 0) buf.copyWithin(0, head, tail);
                  head = 0;
                  tail = live;
                }
                buf.set(value, tail);
                tail += n;
                while (tail - head >= 4) {
                  const len =
                    (buf[head] | (buf[head + 1] << 8) | (buf[head + 2] << 16) | (buf[head + 3] << 24)) >>> 0;
                  if (tail - head < 4 + len) break;
                  const msg = buf.slice(head + 4, head + 4 + len);
                  head += 4 + len;
                  this.onMessage(id, msg);
                }
                if (head === tail) {
                  head = 0;
                  tail = 0;
                }
              }
            }
          } finally {
            closed = true;
            this.conns.delete(id);
            this.onState(id, false);
          }
        })();
        return id;
      } catch {
        // Fall back automatically to WebSocket.
      }
    }
    const wsUrl = url.replace(/^https:/, "wss:").replace(/^http:/, "ws:");
    const ws = new WebSocket(wsUrl);
    ws.binaryType = "arraybuffer";
    const pending = [];
    ws.onopen = () => {
      while (pending.length > 0 && ws.readyState === WebSocket.OPEN) {
        ws.send(pending.shift());
      }
      this.onState(id, true);
    };
    ws.onmessage = (ev) => {
      if (ev.data instanceof ArrayBuffer) {
        this.onMessage(id, new Uint8Array(ev.data));
      }
    };
    ws.onclose = () => {
      pending.length = 0;
      this.conns.delete(id);
      this.onState(id, false);
    };
    this.conns.set(id, {
      kind: "ws",
      send: (d) => {
        if (ws.readyState === WebSocket.OPEN) {
          ws.send(d);
          return true;
        }
        if (ws.readyState === WebSocket.CONNECTING) {
          pending.push(d.slice());
          return true;
        }
        return false;
      },
      close: () => {
        pending.length = 0;
        ws.close();
      },
    });
    return id;
  }

  send(conn, bytes) {
    const c = this.conns.get(conn);
    return c ? c.send(bytes) : false;
  }

  close(conn) {
    const c = this.conns.get(conn);
    if (c) {
      c.close();
      this.conns.delete(conn);
    }
  }
}
