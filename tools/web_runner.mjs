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
const WRELA_HOME = path.join(os.homedir(), ".wrela");
const CHROME_STATE = path.join(WRELA_HOME, "web-chrome.json");
const IDLE_MS = 15 * 60 * 1000;
const BUNDLE_BUDGET_MIB = 6.0;

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".js": "text/javascript; charset=utf-8",
  ".mjs": "text/javascript; charset=utf-8",
  ".ts": "text/javascript; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".wasm": "application/wasm",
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

function measureBrotliBundle(buildDir) {
  const files = [];
  const walk = (dir, prefix) => {
    if (!fs.existsSync(dir)) return;
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) {
        if (ent.name !== "storage" && !ent.name.startsWith(".")) walk(full, `${prefix}${ent.name}/`);
      } else if (ent.isFile()) {
        if (ent.name.startsWith(".")) continue;
        files.push({ label: `${prefix}${ent.name}`, full });
      }
    }
  };
  walk(WEB_DIR, "web/");
  if (buildDir) walk(buildDir, "build/");

  let rawBytes = 0;
  let brBytes = 0;
  for (const f of files) {
    const buf = fs.readFileSync(f.full);
    rawBytes += buf.length;
    const br = zlib.brotliCompressSync(buf, {
      params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 6 },
    });
    brBytes += br.length;
  }
  return {
    fileCount: files.length,
    rawMib: rawBytes / 1048576,
    brMib: brBytes / 1048576,
  };
}

function startCoopCoepServer(buildDir, port = 0) {
  const tsCache = new Map();
  const server = http.createServer((req, res) => {
    const url = new URL(req.url || "/", "http://127.0.0.1");
    let pathname = decodeURIComponent(url.pathname);
    if (pathname === "/") pathname = "/index.html";

    // Strict COOP/COEP headers enable SharedArrayBuffer + WASM threads natively.
    res.setHeader("Cross-Origin-Opener-Policy", "same-origin");
    res.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
    res.setHeader("Cross-Origin-Resource-Policy", "same-origin");
    res.setHeader("Cache-Control", "no-store");

    let filePath = null;
    let stripTs = false;
    if (pathname.startsWith("/build/")) {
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

    if (!filePath || !fs.existsSync(filePath) || !fs.statSync(filePath).isFile()) {
      res.writeHead(404);
      res.end("not found");
      return;
    }

    const ext = stripTs ? ".js" : path.extname(filePath);
    res.setHeader("Content-Type", MIME[ext] || "application/octet-stream");
    if (stripTs) {
      const st = fs.statSync(filePath);
      const cached = tsCache.get(filePath);
      let js;
      if (cached && cached.mtimeMs === st.mtimeMs) {
        js = cached.js;
      } else {
        const src = fs.readFileSync(filePath, "utf8");
        js = stripTypeScriptTypes(src, { mode: "strip" });
        tsCache.set(filePath, { mtimeMs: st.mtimeMs, js });
      }
      res.writeHead(200);
      res.end(js);
      return;
    }
    res.writeHead(200);
    fs.createReadStream(filePath).pipe(res);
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
    if (st.pid) process.kill(st.pid, "SIGTERM");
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

  // Detached idle-exiting watcher wraps Chrome so it uses 0 RAM until touched and auto-exits
  // after 15 minutes of inactivity.
  const watcherCode = `
    const { spawn } = require("node:child_process");
    const fs = require("node:fs");
    const stateFile = process.argv[1];
    const idleMs = Number(process.argv[2]);
    const bin = process.argv[3];
    const args = process.argv.slice(4);
    const child = spawn(bin, args, { stdio: "ignore" });
    child.on("exit", () => process.exit(0));
    setInterval(() => {
      try {
        const st = JSON.parse(fs.readFileSync(stateFile, "utf8"));
        if (Date.now() - (st.lastUsed || 0) > idleMs) {
          child.kill("SIGTERM");
          process.exit(0);
        }
      } catch {
        child.kill("SIGTERM");
        process.exit(0);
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

  const proc = spawn(process.execPath, ["-e", watcherCode, CHROME_STATE, String(IDLE_MS), bin, ...chromeArgs], {
    detached: true,
    stdio: "ignore",
  });
  proc.unref();

  const deadline = Date.now() + 12000;
  while (Date.now() < deadline) {
    try {
      const ver = await fetchJson(`http://127.0.0.1:${debugPort}/json/version`);
      if (ver?.webSocketDebuggerUrl) {
        fs.writeFileSync(
          CHROME_STATE,
          JSON.stringify({ pid: proc.pid, port: debugPort, lastUsed: Date.now() }),
        );
        return debugPort;
      }
    } catch {
      await new Promise((r) => setTimeout(r, 120));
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
      } else if (msg.method) {
        this.events.push(msg);
      }
    });
  }

  async send(method, params = {}) {
    await this.ready;
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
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
  const bundle = measureBrotliBundle(opts.buildDir);
  if (bundle.brMib > BUNDLE_BUDGET_MIB) {
    throw new Error(
      `Compressed bundle ${bundle.brMib.toFixed(2)} MiB exceeds ${BUNDLE_BUDGET_MIB.toFixed(1)} MiB budget`,
    );
  }

  const { server, port } = await startCoopCoepServer(opts.buildDir, 0);
  let targetId = null;
  let cdp = null;
  try {
    const chromePort = await ensureWarmChrome();
    const target = await fetchJson(`http://127.0.0.1:${chromePort}/json/new?about:blank`).catch(async () => {
      const r = await fetch(`http://127.0.0.1:${chromePort}/json/new?about:blank`, { method: "PUT" });
      return r.json();
    });
    targetId = target.id;
    cdp = new CdpClient(target.webSocketDebuggerUrl);

    await cdp.send("Page.enable");
    await cdp.send("Runtime.enable");
    await cdp.send("Log.enable");
    await cdp.send("Emulation.setDeviceMetricsOverride", {
      width: 1280,
      height: 720,
      deviceScaleFactor: 1,
      mobile: false,
    });

    const url = `http://127.0.0.1:${port}/${opts.urlSuffix}`;
    await cdp.send("Page.navigate", { url });

    // Wait for page load + host boot (or clean SwiftShader WebGPU check).
    const deadline = Date.now() + opts.timeoutMs;
    let diag = null;
    while (Date.now() < deadline) {
      const ev = await cdp.send("Runtime.evaluate", {
        expression: `(() => {
          const h = window.__wrelaHost;
          const err = window.__wrelaBootError || null;
          const panels = ["wheel", "grimoire", "replay", "shell"].map(p => !!document.getElementById("panel-" + p));
          const wedges = document.querySelectorAll(".wheel-wedge").length;
          return {
            readyState: document.readyState,
            crossOriginIsolated: self.crossOriginIsolated,
            hasGpu: Boolean(navigator.gpu),
            bootError: err,
            diag: h ? h.getDiagnostics() : null,
            panelsOk: panels.every(Boolean),
            wedges,
          };
        })()`,
        returnByValue: true,
      });
      const val = ev?.result?.value;
      if (val && val.readyState === "complete" && (val.diag?.frameCount >= 1 || val.bootError)) {
        diag = val;
        break;
      }
      await new Promise((r) => setTimeout(r, 100));
    }
    if (!diag) {
      const ev = await cdp.send("Runtime.evaluate", {
        expression: `({
          readyState: document.readyState,
          crossOriginIsolated: self.crossOriginIsolated,
          hasGpu: Boolean(navigator.gpu),
          bootError: window.__wrelaBootError || null,
          diag: window.__wrelaHost ? window.__wrelaHost.getDiagnostics() : null,
          panelsOk: ["wheel","grimoire","replay","shell"].every(p => !!document.getElementById("panel-"+p)),
          wedges: document.querySelectorAll(".wheel-wedge").length,
        })`,
        returnByValue: true,
      });
      diag = ev?.result?.value;
    }

    // Exercise UI overlay interactions + instant replay URL codec right inside real Chrome.
    const uiCheck = await cdp.send("Runtime.evaluate", {
      expression: `(async () => {
        const mod = await import("/ui/replay.js");
        const payload = mod.encodeReplayPayload({ seasonSeed: "s01-test", scene: 16, t: 1.18, speed: 0.25, inputs: [[0,0,1],[1.18,1,0]] });
        const parsed = mod.parseReplayUrl(location.origin + "/#replay=" + payload);
        const wasReplay = !document.getElementById("panel-replay")?.hidden;
        const grimBtn = document.querySelector('.hud-btn[data-panel="grimoire"]');
        grimBtn?.click();
        const grimOpen = !document.getElementById("panel-grimoire")?.hidden;
        const repBtn = document.querySelector('.hud-btn[data-panel="replay"]');
        repBtn?.click();
        const repOpen = !document.getElementById("panel-replay")?.hidden;
        if (!wasReplay) {
          document.querySelector('.hud-btn[data-panel="wheel"]')?.click();
        }
        return {
          replayRoundTripOk: parsed && parsed.seasonSeed === "s01-test" && parsed.scene === 16 && Math.abs(parsed.t - 1.18) < 0.01,
          replayPayloadBytes: payload.length,
          grimOpen,
          repOpen,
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
      })
      .filter((msg) => !msg.includes("requestAdapter() returned null") && !msg.includes("Boot error: navigator.gpu.requestAdapter()"));

    const validationErrors = diag?.diag?.validationErrors || [];
    const totalMs = performance.now() - t0;

    return {
      ok:
        consoleErrors.length === 0 &&
        validationErrors.length === 0 &&
        Boolean(diag?.crossOriginIsolated) &&
        Boolean(diag?.panelsOk) &&
        diag?.wedges === 8 &&
        Boolean(uiCheck?.result?.value?.replayRoundTripOk) &&
        Boolean(uiCheck?.result?.value?.grimOpen) &&
        Boolean(uiCheck?.result?.value?.repOpen) &&
        bundle.brMib <= BUNDLE_BUDGET_MIB,
      totalMs: Number(totalMs.toFixed(1)),
      bundle: {
        files: bundle.fileCount,
        rawMib: Number(bundle.rawMib.toFixed(3)),
        brMib: Number(bundle.brMib.toFixed(3)),
        budgetMib: BUNDLE_BUDGET_MIB,
      },
      crossOriginIsolated: Boolean(diag?.crossOriginIsolated),
      webgpuBooted: Boolean(diag?.diag?.frameCount >= 1),
      bootNote: diag?.bootError || null,
      host: diag?.diag || null,
      ui: uiCheck?.result?.value || null,
      consoleErrors,
      validationErrors,
      shotPath,
    };
  } finally {
    if (cdp) cdp.close();
    if (targetId) {
      try {
        const st = JSON.parse(fs.readFileSync(CHROME_STATE, "utf8"));
        await fetch(`http://127.0.0.1:${st.port}/json/close/${targetId}`).catch(() => {});
      } catch {}
    }
    server.close();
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
