#!/usr/bin/env node
// Pure Node 26 zero-dependency COOP/COEP web server & lazy warm idle-exiting headless Chromium
// verification runner for `tools/w web [--serve | --check | --shot | --diff]`.

import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import zlib from "node:zlib";
import { spawn } from "node:child_process";
import { stripTypeScriptTypes } from "node:module";

const ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), "..");
const WEB_DIR = path.join(ROOT, "web");
const DECK_WASM = path.join(
  ROOT,
  "toolchain/target/deck-wasm/wasm32-unknown-unknown/release/deck.wasm",
);
const DECK_WGSL_DIR = path.join(ROOT, "toolchain/deck/wgsl");
const WRELA_HOME = path.join(os.homedir(), ".wrela");
const CHROME_STATE = path.join(WRELA_HOME, "web-chrome.json");
const IDLE_MS = 15 * 60 * 1000;
const COLD_BOOT_BUDGET_KIB = 500.0;
const DECK_WASM_RAW_BUDGET_KIB = 96.0;
const DECK_WASM_BR_BUDGET_KIB = 42.0;
const HOST_TS_MAX_LINES = 550;
const BUNDLE_WREEL_BUDGET_KIB = 150.0;
const INDEX_HTML_BUDGET_KIB = 2.0;

const COLD_BOOT_WEB_FILES = [
  "index.html",
  "styles.css",
  "host.ts",
  "ui/overlay.js",
  "ui/wheel.js",
  "ui/focus.js",
];

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".mjs": "text/javascript; charset=utf-8",
  ".ts": "text/javascript; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".wasm": "application/wasm",
  ".wreel": "application/octet-stream",
  ".wgsl": "text/plain; charset=utf-8",
  ".svg": "image/svg+xml",
  ".png": "image/png",
};

function parseArgs(argv) {
  const opts = {
    mode: "check",
    buildDir: "",
    port: 0,
    out: "",
    scene: 21,
    view: 0,
    urlSuffix: "",
    timeoutMs: 30000,
    stopChrome: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--serve") opts.mode = "serve";
    else if (a === "--check") opts.mode = "check";
    else if (a === "--shot") opts.mode = "shot";
    else if (a === "--stop") opts.stopChrome = true;
    else if (a === "--build-dir") opts.buildDir = argv[++i];
    else if (a === "--port") opts.port = Number(argv[++i]) || 0;
    else if (a === "--out" || a === "-o") opts.out = argv[++i];
    else if (a === "--scene") opts.scene = Number(argv[++i]) || 21;
    else if (a === "--view") opts.view = Number(argv[++i]) || 0;
    else if (a === "--url-suffix") opts.urlSuffix = argv[++i] || "";
    else if (a === "--timeout-ms") opts.timeoutMs = Number(argv[++i]) || 30000;
  }
  return opts;
}

function stripAndCompactHostTs(src) {
  const stripped = stripTypeScriptTypes(src, { mode: "strip" });
  return stripped
    .replace(/^[ \t]*\/\/.*$/gm, "")
    .replace(/\n\s*\n+/g, "\n")
    .replace(/^[ \t]+/gm, "");
}

function compressBytes(buf) {
  const br = zlib.brotliCompressSync(buf, {
    params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 6 },
  });
  const zstd =
    typeof zlib.zstdCompressSync === "function" ? zlib.zstdCompressSync(buf) : br;
  return { brBytes: br.length, zstdBytes: zstd.length };
}

function measureColdBootPayload(buildDir) {
  const breakdown = {};
  let rawBytes = 0;
  let brBytes = 0;
  let zstdBytes = 0;

  const addBuf = (label, buf) => {
    const c = compressBytes(buf);
    rawBytes += buf.length;
    brBytes += c.brBytes;
    zstdBytes += c.zstdBytes;
    breakdown[label] = {
      rawBytes: buf.length,
      brBytes: c.brBytes,
      zstdBytes: c.zstdBytes,
    };
  };

  for (const rel of COLD_BOOT_WEB_FILES) {
    const full = path.join(WEB_DIR, rel);
    if (!fs.existsSync(full)) continue;
    if (rel === "host.ts") {
      const compact = stripAndCompactHostTs(fs.readFileSync(full, "utf8"));
      addBuf("host.js", Buffer.from(compact, "utf8"));
    } else {
      addBuf(rel, fs.readFileSync(full));
    }
  }

  let deckWasmRawBytes = 0;
  let forbiddenSymbol = "";
  if (fs.existsSync(DECK_WASM)) {
    const buf = fs.readFileSync(DECK_WASM);
    deckWasmRawBytes = buf.length;
    const unstrippedPath = path.join(path.dirname(DECK_WASM), "wrela_deck.wasm");
    const symBuf = fs.existsSync(unstrippedPath) ? fs.readFileSync(unstrippedPath) : buf;
    for (const bad of ["core::fmt", "flt2dec", "workbench"]) {
      if (symBuf.includes(Buffer.from(bad))) forbiddenSymbol = bad;
    }
    addBuf("deck.wasm", buf);
  }

  let bundleWreelRawBytes = 0;
  const bundleWreelPath = buildDir ? path.join(buildDir, "bundle.wreel") : "";
  if (bundleWreelPath && fs.existsSync(bundleWreelPath)) {
    const buf = fs.readFileSync(bundleWreelPath);
    bundleWreelRawBytes = buf.length;
    addBuf("bundle.wreel", buf);
  }

  const hostTsLines = fs.readFileSync(path.join(WEB_DIR, "host.ts"), "utf8").split("\n").length;
  const indexRawBytes = breakdown["index.html"]?.rawBytes || 0;
  return {
    fileCount: Object.keys(breakdown).length,
    rawKib: rawBytes / 1024,
    brKib: brBytes / 1024,
    zstdKib: zstdBytes / 1024,
    indexRawKib: indexRawBytes / 1024,
    deckWasmRawKib: deckWasmRawBytes / 1024,
    deckWasmBrKib: (breakdown["deck.wasm"]?.brBytes || 0) / 1024,
    bundleWreelKib: bundleWreelRawBytes / 1024,
    hostTsLines,
    forbiddenSymbol,
    hasDeckWasm: deckWasmRawBytes > 0,
    hasBundleWreel: bundleWreelRawBytes > 0,
    breakdown,
  };
}

function sendCompressed(req, res, buf, ext, cacheKey = null, mtimeMs = 0, compCache = null) {
  const ae = String(req.headers["accept-encoding"] || "");
  const skipCompress = ext === ".wtape" || ext === ".png";
  res.setHeader("Vary", "Accept-Encoding");
  if (!skipCompress && ae.includes("zstd") && typeof zlib.zstdCompressSync === "function") {
    const ck = cacheKey ? `${cacheKey}:zstd` : null;
    let out = ck && compCache?.get(ck)?.mtimeMs === mtimeMs ? compCache.get(ck).buf : null;
    if (!out) {
      out = zlib.zstdCompressSync(buf);
      if (ck && compCache) compCache.set(ck, { mtimeMs, buf: out });
    }
    res.setHeader("Content-Encoding", "zstd");
    res.writeHead(200);
    res.end(out);
    return;
  }
  if (!skipCompress && ae.includes("br")) {
    const ck = cacheKey ? `${cacheKey}:br` : null;
    let out = ck && compCache?.get(ck)?.mtimeMs === mtimeMs ? compCache.get(ck).buf : null;
    if (!out) {
      out = zlib.brotliCompressSync(buf, {
        params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 5 },
      });
      if (ck && compCache) compCache.set(ck, { mtimeMs, buf: out });
    }
    res.setHeader("Content-Encoding", "br");
    res.writeHead(200);
    res.end(out);
    return;
  }
  res.writeHead(200);
  res.end(buf);
}

function startCoopCoepServer(buildDir, port = 0) {
  const tsCache = new Map();
  const compCache = new Map();
  const earlyHintLinks = [
    "</deck.wasm>; rel=preload; as=fetch; crossorigin",
    "</build/bundle.wreel>; rel=preload; as=fetch; crossorigin",
    "</host.js>; rel=modulepreload; crossorigin",
    "</styles.css>; rel=preload; as=style",
  ];
  const server = http.createServer((req, res) => {
    const url = new URL(req.url || "/", "http://127.0.0.1");
    let pathname;
    try {
      pathname = decodeURIComponent(url.pathname);
    } catch {
      res.writeHead(400);
      res.end("bad url encoding");
      return;
    }
    if (pathname === "/") pathname = "/index.html";

    // Strict COOP/COEP headers enable SharedArrayBuffer + WASM threads natively.
    res.setHeader("Cross-Origin-Opener-Policy", "same-origin");
    res.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
    res.setHeader("Cross-Origin-Resource-Policy", "same-origin");
    res.setHeader("Cache-Control", "no-store");

    let filePath = null;
    let stripTs = false;
    if (pathname === "/deck.wasm") {
      filePath = DECK_WASM;
    } else if (pathname.startsWith("/wgsl/")) {
      const rel = pathname.slice("/wgsl/".length);
      if (!rel || rel.includes("..")) {
        res.writeHead(400);
        res.end("bad path");
        return;
      }
      filePath = path.join(DECK_WGSL_DIR, rel);
    } else if (pathname.startsWith("/build/")) {
      const rel = pathname.slice("/build/".length);
      if (!rel || rel.includes("..")) {
        res.writeHead(400);
        res.end("bad path");
        return;
      }
      filePath = path.join(buildDir, rel);
    } else {
      const rel = pathname.slice(1);
      if (rel.includes("..")) {
        res.writeHead(400);
        res.end("bad path");
        return;
      }
      if (rel === "host.js") {
        filePath = path.join(WEB_DIR, "host.ts");
        stripTs = true;
      } else {
        filePath = path.join(WEB_DIR, rel);
      }
    }

    let st;
    try {
      st = filePath ? fs.statSync(filePath) : null;
    } catch {
      st = null;
    }
    if (!st || !st.isFile()) {
      res.writeHead(404);
      res.end("not found");
      return;
    }

    if (pathname === "/index.html") {
      // Emit standard Link preload headers (Cloudflare Edge converts `web/_headers` Link
      // directives into HTTP/2+3 `103 Early Hints`; avoid raw HTTP/1.1 103 frames locally).
      res.setHeader("Link", earlyHintLinks.join(", "));
    }

    const ext = stripTs ? ".js" : path.extname(filePath);
    res.setHeader("Content-Type", MIME[ext] || "application/octet-stream");
    if (stripTs) {
      const cached = tsCache.get(filePath);
      let jsBuf;
      if (cached && cached.mtimeMs === st.mtimeMs) {
        jsBuf = cached.jsBuf;
      } else {
        const src = fs.readFileSync(filePath, "utf8");
        jsBuf = Buffer.from(stripAndCompactHostTs(src), "utf8");
        tsCache.set(filePath, { mtimeMs: st.mtimeMs, jsBuf });
      }
      sendCompressed(req, res, jsBuf, ".js", filePath, st.mtimeMs, compCache);
      return;
    }
    sendCompressed(req, res, fs.readFileSync(filePath), ext, filePath, st.mtimeMs, compCache);
  });

  return new Promise((resolve, reject) => {
    server.on("error", reject);
    server.listen(port, "127.0.0.1", () => {
      const addr = server.address();
      resolve({ server, port: addr.port });
    });
  });
}

function findChromeBinary() {
  for (const cand of [
    process.env.WRELA_CHROME,
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/Applications/Chromium.app/Contents/MacOS/Chromium",
    "/Applications/Google Chrome Canary.app/Contents/MacOS/Google Chrome Canary",
    "/usr/bin/google-chrome",
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
  ]) {
    if (cand && fs.existsSync(cand)) return cand;
  }
  return null;
}

async function fetchJson(url) {
  const r = await fetch(url);
  if (!r.ok) throw new Error(`HTTP ${r.status} for ${url}`);
  return r.json();
}

function stopWarmChrome() {
  if (!fs.existsSync(CHROME_STATE)) return;
  try {
    const st = JSON.parse(fs.readFileSync(CHROME_STATE, "utf8"));
    // Kill both the Chrome child (if recorded) and the watcher process so Chrome is never orphaned.
    for (const pid of [st.chromePid, st.pid]) {
      if (typeof pid === "number" && pid > 1) {
        try {
          process.kill(pid, "SIGTERM");
        } catch {}
      }
    }
  } catch {
    // Already exited.
  }
  try {
    fs.unlinkSync(CHROME_STATE);
  } catch {}
}

async function ensureWarmChrome() {
  fs.mkdirSync(WRELA_HOME, { recursive: true });
  if (fs.existsSync(CHROME_STATE)) {
    try {
      const st = JSON.parse(fs.readFileSync(CHROME_STATE, "utf8"));
      if (st.port) {
        const ver = await fetchJson(`http://127.0.0.1:${st.port}/json/version`);
        if (ver?.webSocketDebuggerUrl) {
          st.lastUsed = Date.now();
          fs.writeFileSync(CHROME_STATE, JSON.stringify(st));
          return st.port;
        }
      }
    } catch {
      stopWarmChrome();
    }
  }

  const bin = findChromeBinary();
  if (!bin) throw new Error("No Chromium / Google Chrome binary found");

  const userDataDir = path.join(WRELA_HOME, "web-chrome-profile");
  fs.mkdirSync(userDataDir, { recursive: true });
  const debugPort = 9333 + Math.floor(Math.random() * 400);

  // Detached idle-exiting watcher wraps Chrome so it uses 0 RAM until touched, auto-exits
  // after 15 minutes of inactivity, and tears down Chrome cleanly on SIGTERM/SIGINT.
  const watcherCode = `
    const { spawn } = require("node:child_process");
    const fs = require("node:fs");
    const stateFile = process.argv[1];
    const idleMs = Number(process.argv[2]);
    const debugPort = Number(process.argv[3]);
    const bin = process.argv[4];
    const args = process.argv.slice(5);
    const child = spawn(bin, args, { stdio: "ignore" });
    const recordChromePid = () => {
      try {
        const cur = fs.existsSync(stateFile) ? JSON.parse(fs.readFileSync(stateFile, "utf8")) : {};
        fs.writeFileSync(stateFile, JSON.stringify({
          ...cur,
          pid: process.pid,
          chromePid: child.pid,
          port: debugPort,
          lastUsed: cur.lastUsed || Date.now(),
        }));
      } catch {}
    };
    recordChromePid();
    const shutdown = () => {
      try { child.kill("SIGTERM"); } catch {}
      setTimeout(() => {
        try { child.kill("SIGKILL"); } catch {}
        process.exit(0);
      }, 400).unref();
    };
    process.on("SIGTERM", shutdown);
    process.on("SIGINT", shutdown);
    child.on("exit", () => process.exit(0));
    setInterval(() => {
      try {
        const st = JSON.parse(fs.readFileSync(stateFile, "utf8"));
        if (Date.now() - (st.lastUsed || 0) > idleMs) {
          shutdown();
        }
      } catch {
        shutdown();
      }
    }, 30000);
  `;

  const chromeArgs = [
    "--headless=new",
    "--no-sandbox",
    "--disable-gpu-sandbox",
    "--enable-unsafe-webgpu",
    "--enable-unsafe-swiftshader",
    "--use-gl=angle",
    "--use-angle=swiftshader",
    "--disable-dawn-features=timestamp_quantization",
    "--window-size=1280,720",
    `--remote-debugging-port=${debugPort}`,
    `--user-data-dir=${userDataDir}`,
    "about:blank",
  ];

  const proc = spawn(
    process.execPath,
    ["-e", watcherCode, CHROME_STATE, String(IDLE_MS), String(debugPort), bin, ...chromeArgs],
    {
      detached: true,
      stdio: "ignore",
    },
  );
  proc.unref();

  const deadline = Date.now() + 12000;
  let attempt = 0;
  while (Date.now() < deadline) {
    try {
      const ver = await fetchJson(`http://127.0.0.1:${debugPort}/json/version`);
      if (ver?.webSocketDebuggerUrl) {
        let chromePid = null;
        try {
          const cur = JSON.parse(fs.readFileSync(CHROME_STATE, "utf8"));
          chromePid = cur.chromePid ?? null;
        } catch {}
        fs.writeFileSync(
          CHROME_STATE,
          JSON.stringify({ pid: proc.pid, chromePid, port: debugPort, lastUsed: Date.now() }),
        );
        return debugPort;
      }
    } catch {
      await new Promise((r) => setTimeout(r, attempt < 25 ? 20 : 50));
      attempt++;
    }
  }
  throw new Error("Timed out waiting for headless Chromium CDP endpoint");
}

class CdpClient {
  constructor(wsUrl) {
    this.ws = new WebSocket(wsUrl);
    this.nextId = 1;
    this.pending = new Map();
    this.events = [];
    this.ready = new Promise((resolve, reject) => {
      this.ws.addEventListener("open", () => resolve());
      this.ws.addEventListener("error", (e) => reject(e));
    });
    this.ws.addEventListener("message", (ev) => {
      const msg = JSON.parse(String(ev.data));
      if (msg.id && this.pending.has(msg.id)) {
        const { resolve, reject } = this.pending.get(msg.id);
        this.pending.delete(msg.id);
        if (msg.error) reject(new Error(msg.error.message || JSON.stringify(msg.error)));
        else resolve(msg.result);
      } else if (
        msg.method === "Runtime.exceptionThrown" ||
        (msg.method === "Runtime.consoleAPICalled" && msg.params?.type === "error")
      ) {
        this.events.push(msg);
      }
    });
  }

  async send(method, params = {}, timeoutMs = 15000) {
    await this.ready;
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        if (this.pending.has(id)) {
          this.pending.delete(id);
          reject(new Error(`CDP ${method} timed out after ${timeoutMs}ms`));
        }
      }, timeoutMs);
      this.pending.set(id, {
        resolve: (v) => {
          clearTimeout(timer);
          resolve(v);
        },
        reject: (e) => {
          clearTimeout(timer);
          reject(e);
        },
      });
      this.ws.send(JSON.stringify({ id, method, params }));
    });
  }

  close() {
    try {
      this.ws.close();
    } catch {}
  }
}

async function runInBrowser(opts) {
  const t0 = performance.now();
  // Overlap Chrome startup and HTTP server bind with synchronous cold-boot payload measurement.
  const serverPromise = startCoopCoepServer(opts.buildDir, 0);
  const chromePromise = ensureWarmChrome();
  let server = null;
  let targetId = null;
  let cdp = null;
  try {
    const payload = measureColdBootPayload(opts.buildDir);
    if (!payload.hasDeckWasm) {
      throw new Error(`Missing deck.wasm at ${DECK_WASM}`);
    }
    if (!payload.hasBundleWreel) {
      throw new Error(`Missing bundle.wreel in ${opts.buildDir}`);
    }
    if (payload.forbiddenSymbol) {
      throw new Error(`Forbidden symbol '${payload.forbiddenSymbol}' found in deck.wasm`);
    }
    if (payload.hostTsLines > HOST_TS_MAX_LINES) {
      throw new Error(`web/host.ts has ${payload.hostTsLines} lines (budget <= ${HOST_TS_MAX_LINES})`);
    }
    if (payload.indexRawKib > INDEX_HTML_BUDGET_KIB) {
      throw new Error(
        `index.html ${payload.indexRawKib.toFixed(2)} KiB exceeds ${INDEX_HTML_BUDGET_KIB.toFixed(1)} KiB budget`,
      );
    }
    if (payload.deckWasmRawKib > DECK_WASM_RAW_BUDGET_KIB || payload.deckWasmBrKib > DECK_WASM_BR_BUDGET_KIB) {
      throw new Error(
        `deck.wasm ${payload.deckWasmRawKib.toFixed(1)} KiB raw / ${payload.deckWasmBrKib.toFixed(1)} KiB br exceeds ${DECK_WASM_RAW_BUDGET_KIB}/${DECK_WASM_BR_BUDGET_KIB} KiB budget`,
      );
    }
    if (payload.bundleWreelKib > BUNDLE_WREEL_BUDGET_KIB) {
      throw new Error(
        `bundle.wreel ${payload.bundleWreelKib.toFixed(1)} KiB exceeds ${BUNDLE_WREEL_BUDGET_KIB.toFixed(1)} KiB budget`,
      );
    }
    if (payload.brKib > COLD_BOOT_BUDGET_KIB || payload.zstdKib > COLD_BOOT_BUDGET_KIB) {
      throw new Error(
        `Streamed cold-boot payload (${payload.brKib.toFixed(1)} KiB br / ${payload.zstdKib.toFixed(1)} KiB zstd) exceeds ${COLD_BOOT_BUDGET_KIB.toFixed(0)} KiB budget`,
      );
    }

    const [srv, chromePort] = await Promise.all([serverPromise, chromePromise]);
    server = srv.server;
    const port = srv.port;
    const target = await fetchJson(`http://127.0.0.1:${chromePort}/json/new?about:blank`).catch(async () => {
      const r = await fetch(`http://127.0.0.1:${chromePort}/json/new?about:blank`, { method: "PUT" });
      return r.json();
    });
    targetId = target.id;
    cdp = new CdpClient(target.webSocketDebuggerUrl);

    await Promise.all([
      cdp.send("Page.enable"),
      cdp.send("Runtime.enable"),
      cdp.send("Log.enable"),
      cdp.send("Emulation.setDeviceMetricsOverride", {
        width: 1280,
        height: 720,
        deviceScaleFactor: 1,
        mobile: false,
      }),
    ]);

    const url = `http://127.0.0.1:${port}/${opts.urlSuffix}`;
    await cdp.send("Page.navigate", { url });

    // Wait for page load + host boot (or clean SwiftShader WebGPU check).
    const deadline = Date.now() + opts.timeoutMs;
    while (Date.now() < deadline) {
      const ev = await cdp.send("Runtime.evaluate", {
        expression: `(() => {
          const h = window.__wrelaHost;
          const err = window.__wrelaBootError || null;
          return {
            readyState: document.readyState,
            bootError: err,
            frameCount: h ? h.frameCount || h.getDiagnostics()?.frameCount || 0 : 0,
          };
        })()`,
        returnByValue: true,
      });
      const val = ev?.result?.value;
      // Require at least 2 rendered frames so steady-state frame loop + async GPU errors are tested.
      if (val && val.readyState === "complete" && (val.frameCount >= 2 || val.bootError)) {
        break;
      }
      await new Promise((r) => setTimeout(r, 25));
    }
    // Pause further rAF submissions once 2 frames have rendered so software WebGPU
    // (SwiftShader) can drain submitted work without an unbounded backlog, flush
    // async uncapturederror microtasks, and read final diagnostics in a single CDP round-trip.
    const diagEv = await cdp.send(
      "Runtime.evaluate",
      {
        expression: `(async () => {
          const h = window.__wrelaHost;
          if (h) h.running = false;
          if (h?.device?.queue?.onSubmittedWorkDone) {
            await Promise.race([
              h.device.queue.onSubmittedWorkDone(),
              new Promise((r) => setTimeout(r, 10000)),
            ]);
          }
          await new Promise((r) => setTimeout(r, 60));
          return {
            readyState: document.readyState,
            crossOriginIsolated: self.crossOriginIsolated,
            hasGpu: Boolean(navigator.gpu),
            bootError: window.__wrelaBootError || null,
            diag: window.__wrelaHost ? window.__wrelaHost.getDiagnostics() : null,
            cal: window.__wrelaCal || null,
            bootWtape: window.__wrelaBootWtape || null,
            spellTreeCount: window.__wrelaSpellTree?.root?.length || 0,
            panelsOk: ["wheel","grimoire","replay","shell"].every(p => !!document.getElementById("panel-"+p)),
            wedges: document.querySelectorAll(".wheel-wedge").length,
          };
        })()`,
        awaitPromise: true,
        returnByValue: true,
      },
      20000,
    );
    const diag = diagEv?.result?.value;

    // Exercise UI overlay interactions, wired `engine.wasm` Spell Workbench, XSS sanitization,
    // Grimoire schema validation, zero backdrop-filter rules, offline shell guards, and replay codec.
    const uiCheck = await cdp.send("Runtime.evaluate", {
      expression: `(async () => {
        const spellTree = window.__wrelaSpellTree;
        const parryRes = window.__wrelaCompileSpell ? await window.__wrelaCompileSpell("through sand", "burn air strike") : null;
        const h = window.__wrelaHost;
        const d = h ? h.getDiagnostics() : null;
        const wreelOk = Boolean(d && d.wreelLoaded && d.wreelBytes > 0 && d.wgslModules <= 8 && d.modal16Bytes > 0 && d.modal16Bytes < 1536);

        // Verify zero backdrop-filter declarations exist in loaded stylesheets.
        let backdropRules = 0;
        for (const sheet of Array.from(document.styleSheets)) {
          try {
            for (const rule of Array.from(sheet.cssRules || [])) {
              if (String(rule.cssText || "").includes("backdrop-filter")) backdropRules++;
            }
          } catch {}
        }

        const repMod = await import("/ui/replay.js");
        const grimMod = await import("/ui/grimoire.js");
        const payload = repMod.encodeReplayPayload({ seasonSeed: "s01-test", scene: 16, t: 1.18, speed: 0.25, inputs: [[0,0,1],[1.18,1,0]] });
        const parsed = repMod.parseReplayUrl(location.origin + "/#replay=" + payload);

        // H5 XSS regression check: malicious replay seed must be sanitized and never execute script.
        const xssJson = JSON.stringify({ v: 1, s: '<img src=x onerror="window.__wrelaXss=1">', sc: 16, t: 1.0, sp: 0.25, in: [] });
        const xssB64 = btoa(xssJson).replace(/\\+/g, "-").replace(/\\//g, "_").replace(/=+$/, "");
        const xssParsed = repMod.parseReplayUrl(location.origin + "/#replay=" + xssB64);
        const xssSanitized = Boolean(xssParsed && !xssParsed.seasonSeed.includes("<") && !window.__wrelaXss);

        // M13 Grimoire schema validation check.
        const invalidTreeRejected = !grimMod.isValidTongueTree({ root: [null, 1, 2, 3, 4, 5, 6, 7] });

        const wasReplay = !document.getElementById("panel-replay")?.hidden;
        document.querySelector('.hud-btn[data-panel="grimoire"]')?.click();
        await Promise.resolve();
        const grimOpen = !document.getElementById("panel-grimoire")?.hidden;
        const grimInertWheel = Boolean(document.getElementById("panel-wheel")?.inert);
        document.querySelector('.hud-btn[data-panel="replay"]')?.click();
        for (let t = 0; t < 40 && !document.getElementById("rep-offline"); t++) {
          await new Promise((r) => setTimeout(r, 5));
        }
        const repOpen = !document.getElementById("panel-replay")?.hidden;

        // M14 Replay "Play Offline" must release replay time control back to live simulation.
        document.getElementById("rep-offline")?.click();
        const playOfflineReleased =
          document.getElementById("panel-replay")?.hidden === true &&
          window.__wrelaHost?.overlay?.isReplayActive?.() === false;

        // H6 Offline shell must NEVER fake verified/authenticated status.
        const authStatus = window.__wrelaHost?.overlay?.handleHostService?.("auth/status", new Uint8Array(0));
        const verifyStatus = window.__wrelaHost?.overlay?.handleHostService?.("verify/status", new Uint8Array(0));
        const shellHonest = authStatus === "unauthenticated" && verifyStatus === "unverified";

        if (wasReplay) {
          document.querySelector('.hud-btn[data-panel="replay"]')?.click();
        }
        return {
          spellWorkbenchOk:
            spellTree?.root?.length === 8 &&
            parryRes?.parryLanded === true &&
            parryRes?.opLen > 0 &&
            parryRes?.wireBytes > 0 &&
            parryRes?.wireBytes <= 1200,
          spellParry: parryRes,
          wreelOk,
          zeroBackdropFilter: backdropRules === 0,
          grimInertWheel,
          replayRoundTripOk: parsed && parsed.seasonSeed === "s01-test" && parsed.scene === 16 && Math.abs(parsed.t - 1.18) < 0.01,
          replayPayloadBytes: payload.length,
          xssSanitized,
          invalidTreeRejected,
          grimOpen,
          repOpen,
          playOfflineReleased,
          shellHonest,
        };
      })()`,
      awaitPromise: true,
      returnByValue: true,
    });

    let shotPath = null;
    if (opts.mode === "shot" && opts.out) {
      const cap = await cdp.send("Page.captureScreenshot", { format: "png" });
      fs.mkdirSync(path.dirname(path.resolve(opts.out)), { recursive: true });
      fs.writeFileSync(opts.out, Buffer.from(cap.data, "base64"));
      shotPath = path.resolve(opts.out);
    }

    const consoleErrors = cdp.events
      .filter((e) => e.method === "Runtime.exceptionThrown" || (e.method === "Runtime.consoleAPICalled" && e.params?.type === "error"))
      .map((e) => {
        if (e.method === "Runtime.exceptionThrown") {
          return e.params?.exceptionDetails?.text || "uncaught exception";
        }
        return (e.params?.args || []).map((a) => a.value || a.description || "").join(" ");
      });

    const validationErrors = diag?.diag?.validationErrors || [];
    const totalMs = performance.now() - t0;
    const webgpuBooted = Boolean(diag?.diag?.frameCount >= 2 && !diag?.bootError);
    const ui = uiCheck?.result?.value || {};
    const cal = diag?.cal || null;
    const calOk = Boolean(
      cal &&
        ["low_ram", "balanced", "desktop"].includes(cal.tier) &&
        ["8x8", "16x4"].includes(cal.workgroupShape) &&
        Number(cal.vramBudgetMib) >= 48,
    );

    return {
      ok:
        webgpuBooted &&
        consoleErrors.length === 0 &&
        validationErrors.length === 0 &&
        Boolean(diag?.crossOriginIsolated) &&
        Boolean(diag?.panelsOk) &&
        diag?.wedges === 8 &&
        calOk &&
        Boolean(ui.spellWorkbenchOk) &&
        Boolean(ui.wreelOk) &&
        Boolean(ui.zeroBackdropFilter) &&
        Boolean(ui.grimInertWheel) &&
        Boolean(ui.replayRoundTripOk) &&
        Boolean(ui.xssSanitized) &&
        Boolean(ui.invalidTreeRejected) &&
        Boolean(ui.grimOpen) &&
        Boolean(ui.repOpen) &&
        Boolean(ui.playOfflineReleased) &&
        Boolean(ui.shellHonest) &&
        payload.brKib <= COLD_BOOT_BUDGET_KIB &&
        payload.zstdKib <= COLD_BOOT_BUDGET_KIB,
      totalMs: Number(totalMs.toFixed(1)),
      coldBoot: {
        files: payload.fileCount,
        rawKib: Number(payload.rawKib.toFixed(1)),
        brKib: Number(payload.brKib.toFixed(1)),
        zstdKib: Number(payload.zstdKib.toFixed(1)),
        budgetKib: COLD_BOOT_BUDGET_KIB,
        indexRawKib: Number(payload.indexRawKib.toFixed(2)),
        deckWasmRawKib: Number(payload.deckWasmRawKib.toFixed(1)),
        deckWasmBrKib: Number(payload.deckWasmBrKib.toFixed(1)),
        bundleWreelKib: Number(payload.bundleWreelKib.toFixed(1)),
        hostTsLines: payload.hostTsLines,
      },
      calibration: cal,
      crossOriginIsolated: Boolean(diag?.crossOriginIsolated),
      webgpuBooted,
      bootNote: diag?.bootError || null,
      host: diag?.diag || null,
      ui,
      consoleErrors,
      validationErrors,
      shotPath,
    };
  } finally {
    if (cdp) {
      await cdp
        .send(
          "Runtime.evaluate",
          {
            expression: `(() => {
              const h = window.__wrelaHost;
              if (h) {
                h.running = false;
                try { h.device?.destroy?.(); } catch {}
              }
            })()`,
            returnByValue: true,
          },
          2000,
        )
        .catch(() => {});
      cdp.close();
    }
    if (targetId) {
      try {
        const st = JSON.parse(fs.readFileSync(CHROME_STATE, "utf8"));
        await fetch(`http://127.0.0.1:${st.port}/json/close/${targetId}`).catch(() => {});
      } catch {}
    }
    if (server) {
      server.close();
    } else {
      await serverPromise.then((s) => s.server.close()).catch(() => {});
    }
    await chromePromise.catch(() => {});
    // Stop headless SwiftShader Chromium immediately after one-shot check/shot so software
    // WebGPU never keeps burning CPU cores in the background between turns.
    stopWarmChrome();
  }
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.stopChrome) {
    stopWarmChrome();
    console.log("web: stopped warm headless Chromium");
    return;
  }
  if (opts.mode === "serve") {
    const port = opts.port || 8080;
    const { port: bound } = await startCoopCoepServer(opts.buildDir, port);
    console.log(`wrela web dev server (COOP/COEP) listening on http://127.0.0.1:${bound}/`);
    console.log(`  build dir: ${opts.buildDir}`);
    console.log(`  replay example: http://127.0.0.1:${bound}/#replay=eyJ2IjoxLCJzIjoiczAxLTlmNGMyYTE4Iiwic2MiOjE2LCJ0IjoxLjE4LCJzcCI6MC4yNSwiaW4iOltbMCwwLDFdLFsxLjE4LDEsMF1dfQ`);
    console.log(`  calibration route: http://127.0.0.1:${bound}/?calibrate=1`);
    return;
  }

  const res = await runInBrowser(opts);
  console.log(JSON.stringify(res, null, 2));
  if (!res.ok) process.exit(1);
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
