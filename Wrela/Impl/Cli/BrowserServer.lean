/-
Pure-Lean COOP/COEP Localhost HTTP Server & Headless Chromium WebGPU Devloop Driver
(`Wrela.Impl.Cli.BrowserServer`).

Zero `Lean.*` imports, zero `@[extern]`, zero `partial`, zero `unsafe`, zero Python/Node/Bash.
Uses Lean `v4.36.0`'s built-in `Std.Async.TCP` to serve `web/` with strict COOP/COEP headers
(`Cross-Origin-Opener-Policy: same-origin`, `Cross-Origin-Embedder-Policy: require-corp`)
and drives pinned headless Chrome/Chromium (Dawn/Metal on macOS, Dawn/Vulkan on Linux) for
`w web --check`, `w web --serve`, `w web --shot`, `w shot`, `w diff`, `w probe`, and `w perf`.
-/

import Std.Async.TCP
import Std.Data.HashMap.Basic
import Wrela.Impl.Codec.Png

namespace Wrela.Impl.Cli.BrowserServer

open Std.Async
open Std.Net
open Wrela.Impl.Codec.Png

private def contentTypeOf (path : String) : String :=
  if path.endsWith ".html" then "text/html; charset=utf-8"
  else if path.endsWith ".js" then "application/javascript; charset=utf-8"
  else if path.endsWith ".css" then "text/css; charset=utf-8"
  else if path.endsWith ".wasm" then "application/wasm"
  else if path.endsWith ".wgsl" then "text/plain; charset=utf-8"
  else if path.endsWith ".png" then "image/png"
  else "application/octet-stream"

/-- Finds byte offset immediately after `\r\n\r\n` in raw HTTP request bytes. -/
private def findHeaderEnd (bs : ByteArray) : Option Nat :=
  let n := bs.size
  if n < 4 then none
  else
    Id.run do
      for i in [:n - 3] do
        if bs.get! i == 13 && bs.get! (i + 1) == 10 &&
           bs.get! (i + 2) == 13 && bs.get! (i + 3) == 10 then
          return some (i + 4)
      return none

/-- Extracts `Content-Length` integer from HTTP headers (case-insensitive). -/
private def parseContentLength (hdrStr : String) : Nat :=
  let lines := hdrStr.splitOn "\r\n"
  let found := lines.find? fun l => l.toLower.startsWith "content-length:"
  match found with
  | none => 0
  | some l =>
    let val := (l.drop 15).trimAscii.toString
    val.toNat?.getD 0

/-- Parses `(method, path, query)` from `GET /foo?bar HTTP/1.1`. -/
private def parseMethodAndPath (hdrStr : String) : String × String × String :=
  let firstLine := (hdrStr.splitOn "\r\n").headD ""
  let parts := firstLine.splitOn " "
  let method := if parts.length >= 1 then parts[0]! else "GET"
  let rawPath := if parts.length >= 2 then parts[1]! else "/"
  match rawPath.splitOn "?" with
  | p :: q :: _ =>
    let path := if p == "/" then "/index.gen.html" else p
    (method, path, q)
  | _ =>
    let path := if rawPath == "/" then "/index.gen.html" else rawPath
    (method, path, "")

private def parseIdxQuery (query : String) : Option Nat :=
  match query.splitOn "idx=" with
  | _ :: rest :: _ => ((rest.takeWhile Char.isDigit).toString).toNat?
  | _ => none

/-- Reads a complete HTTP/1.1 request (headers + `Content-Length` body, bounded by `maxChunks`). -/
private def readFullHttpRequest (client : TCP.Socket.Client) : IO (Option (String × String × String × ByteArray)) := do
  let mut buf : ByteArray := ByteArray.empty
  let mut hdrEnd? : Option Nat := none
  let mut contentLen : Nat := 0
  for _ in [:256] do
    let chunkOpt ← (client.recv? 65536).block
    match chunkOpt with
    | none => break
    | some chunk =>
      if chunk.isEmpty then break
      buf := buf ++ chunk
      if hdrEnd?.isNone then
        match findHeaderEnd buf with
        | some he =>
          hdrEnd? := some he
          let hdrStr := (String.fromUTF8? (buf.extract 0 he)).getD ""
          contentLen := parseContentLength hdrStr
        | none => pure ()
      match hdrEnd? with
      | some he =>
        if buf.size >= he + contentLen then
          break
      | none => pure ()
  match hdrEnd? with
  | none => pure none
  | some he =>
    let hdrStr := (String.fromUTF8? (buf.extract 0 he)).getD ""
    let (method, path, query) := parseMethodAndPath hdrStr
    let body := buf.extract he (min buf.size (he + contentLen))
    pure (some (method, path, query, body))

private def isSafeRelPath (rel : String) : Bool :=
  if rel.isEmpty || rel.contains '\\' || rel.contains '\x00' then false
  else
    let segs := rel.splitOn "/"
    segs.all (fun s => s != ".." && s != "." && !s.isEmpty)

private structure ServerCallbacks where
  reportProm   : IO.Promise (Option String)
  rgbaRef      : IO.Ref (Option ByteArray)
  batchRgbaRef : IO.Ref (Std.HashMap Nat ByteArray)
  batchAxRef   : IO.Ref (Std.HashMap Nat String)
  fetchAx?     : Option (IO (Except String String))

/-- Serves a single HTTP/1.1 connection over `Std.Async.TCP` with strict COOP/COEP headers. -/
private def handleHttpConn (client : TCP.Socket.Client) (webRoot : System.FilePath)
    (cb? : Option ServerCallbacks) : IO Unit := do
  let reqOpt ← readFullHttpRequest client
  match reqOpt with
  | none => pure ()
  | some (method, rel, query, reqBody) =>
    let resp ←
      if method == "POST" && rel == "/__wrela_report" then
        match cb? with
        | some cb =>
          match String.fromUTF8? reqBody with
          | some s => cb.reportProm.resolve (some s)
          | none => pure ()
        | none => pure ()
        let msg := "ok"
        pure ((
          "HTTP/1.1 200 OK\r\n" ++
          "Content-Length: 2\r\n" ++
          "Connection: close\r\n\r\n" ++ msg).toUTF8)
      else if method == "POST" && rel == "/__wrela_rgba" then
        match cb? with
        | some cb =>
          match parseIdxQuery query with
          | some idx => cb.batchRgbaRef.modify (fun mp => mp.insert idx reqBody)
          | none => cb.rgbaRef.set (some reqBody)
        | none => pure ()
        let msg := "ok"
        pure ((
          "HTTP/1.1 200 OK\r\n" ++
          "Content-Length: 2\r\n" ++
          "Connection: close\r\n\r\n" ++ msg).toUTF8)
      else if method == "POST" && rel == "/__wrela_ax" then
        match cb? with
        | some cb =>
          if let (some idx, some fetchAx) := (parseIdxQuery query, cb.fetchAx?) then
            let axStr ← match ← fetchAx with
              | .ok s => pure s
              | .error e => pure s!"CDP_ERROR:{e}"
            cb.batchAxRef.modify (fun mp => mp.insert idx axStr)
        | none => pure ()
        let msg := "ok"
        pure ((
          "HTTP/1.1 200 OK\r\n" ++
          "Content-Length: 2\r\n" ++
          "Connection: close\r\n\r\n" ++ msg).toUTF8)
      else
        let cleanRel := if rel.startsWith "/" then (rel.drop 1).toString else rel
        let fullPath := webRoot / cleanRel
        if isSafeRelPath cleanRel && cleanRel.contains '.' && (← fullPath.pathExists) then
          let body ← IO.FS.readBinFile fullPath
          let hdr :=
            "HTTP/1.1 200 OK\r\n" ++
            "Content-Type: " ++ contentTypeOf cleanRel ++ "\r\n" ++
            "Content-Length: " ++ toString body.size ++ "\r\n" ++
            "Cross-Origin-Opener-Policy: same-origin\r\n" ++
            "Cross-Origin-Embedder-Policy: require-corp\r\n" ++
            "Cache-Control: no-store\r\n" ++
            "Connection: close\r\n\r\n"
          pure (hdr.toUTF8 ++ body)
        else
          let msg := "Not Found"
          let hdr :=
            "HTTP/1.1 404 Not Found\r\n" ++
            "Content-Length: " ++ toString msg.length ++ "\r\n" ++
            "Connection: close\r\n\r\n" ++ msg
          pure hdr.toUTF8
    let _ ← (client.send resp).block
    let _ ← client.shutdown.block
    pure ()

/-- Finds Chrome/Chromium executable on macOS or Linux (`pop-os`). -/
def findChromiumBin : IO (Option String) := do
  let candidates : List String := [
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/Applications/Chromium.app/Contents/Chromium",
    "/Applications/Chromium.app/Contents/MacOS/Chromium",
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
    "/usr/bin/google-chrome"
  ]
  for c in candidates do
    if ← System.FilePath.pathExists c then
      return some c
  pure none

/-- Spawns a background COOP/COEP localhost HTTP server serving `web/` on an ephemeral port
    (or `requestedPort` when non-zero) for up to `maxReqs` requests.
    Returns `(boundPort, stopServer)` where `stopServer` cleanly wakes `accept` and joins
    the accept task so the Lean runtime exits cleanly with zero hanging tasks. -/
def spawnCoopServer (requestedPort : UInt16) (maxReqs : Nat)
    (cb? : Option ServerCallbacks := none) : IO (UInt16 × IO Unit) := do
  let srv ← TCP.Socket.Server.mk
  srv.bind (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := requestedPort })
  srv.listen 64
  let boundAddr ← srv.getSockName
  let boundPort := boundAddr.port
  let stopFlag ← IO.mkRef false
  let task ← IO.asTask do
    for _ in [:maxReqs] do
      if ← stopFlag.get then
        break
      try
        let client ← srv.accept.block
        if ← stopFlag.get then
          try
            let _ ← client.shutdown.block
          catch _ => pure ()
          break
        let _ ← IO.asTask do
          try
            handleHttpConn client "web" cb?
          catch _ => pure ()
        pure ()
      catch _ =>
        break
  let stopServer : IO Unit := do
    stopFlag.set true
    try
      let wake ← TCP.Socket.Client.mk
      let _ ← (wake.connect (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := boundPort })).block
      let _ ← wake.shutdown.block
    catch _ => pure ()
    let _ ← IO.wait task
    pure ()
  pure (boundPort, stopServer)

/-- Runs a foreground COOP/COEP HTTP server on `port` (`w web --serve`). -/
def serveWebForeground (port : UInt16 := 8080) (maxReqs : Nat := 100000) : IO UInt32 := do
  let srv ← TCP.Socket.Server.mk
  srv.bind (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := port })
  srv.listen 64
  let boundAddr ← srv.getSockName
  IO.println s!"wrela COOP/COEP server listening on http://127.0.0.1:{boundAddr.port}/index.gen.html"
  for _ in [:maxReqs] do
    try
      let client ← srv.accept.block
      let _ ← IO.asTask do
        try
          handleHttpConn client "web" none
        catch _ => pure ()
      pure ()
    catch _ =>
      break
  pure 0

/-- Queries Chromium's real CDP endpoint (`GET /json` -> RFC 6455 WebSocket upgrade ->
    `Accessibility.getFullAXTree`) purely in Lean over `Std.Async.TCP` (zero Node/Python!). -/
private def fetchCdpAxTree (cdpPort : UInt16) : IO (Except String String) := do
  -- 1. HTTP GET /json to discover page WebSocket path
  let c1 ← TCP.Socket.Client.mk
  try
    let _ ← (c1.connect (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := cdpPort })).block
    let req := s!"GET /json HTTP/1.1\r\nHost: 127.0.0.1:{cdpPort}\r\nConnection: close\r\n\r\n"
    let _ ← (c1.send req.toUTF8).block
    let mut raw : ByteArray := ByteArray.empty
    let mut hdrEnd? : Option Nat := none
    let mut contentLen : Nat := 0
    for _ in [:64] do
      match ← (c1.recv? 16384).block with
      | none => break
      | some chunk =>
        if chunk.isEmpty then break
        raw := raw ++ chunk
        if hdrEnd?.isNone then
          match findHeaderEnd raw with
          | some he =>
            hdrEnd? := some he
            let hdrStr := (String.fromUTF8? (raw.extract 0 he)).getD ""
            contentLen := parseContentLength hdrStr
          | none => pure ()
        match hdrEnd? with
        | some he =>
          if contentLen > 0 && raw.size >= he + contentLen then
            break
        | none => pure ()
    let _ ← c1.shutdown.block
    let jsonStr := (String.fromUTF8? raw).getD ""
    let wsPath :=
      match jsonStr.splitOn "\"webSocketDebuggerUrl\"" with
      | _ :: afterKey :: _ =>
        match afterKey.splitOn "/devtools/page/" with
        | _ :: idRest :: _ =>
          let pageId := (idRest.takeWhile (· != '"')).toString
          s!"/devtools/page/{pageId}"
        | _ => ""
      | _ => ""
    if wsPath.isEmpty then
      return .error s!"CDP /json missing webSocketDebuggerUrl (got {jsonStr.length} B)"
    -- 2. RFC 6455 WebSocket handshake + masked text frame `Accessibility.getFullAXTree`
    let c2 ← TCP.Socket.Client.mk
    let _ ← (c2.connect (SocketAddress.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := cdpPort })).block
    let wsReq :=
      s!"GET {wsPath} HTTP/1.1\r\n" ++
      s!"Host: 127.0.0.1:{cdpPort}\r\n" ++
      "Upgrade: websocket\r\n" ++
      "Connection: Upgrade\r\n" ++
      "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n" ++
      "Sec-WebSocket-Version: 13\r\n\r\n"
    let _ ← (c2.send wsReq.toUTF8).block
    -- Read HTTP 101 Switching Protocols response
    let mut hsBuf : ByteArray := ByteArray.empty
    for _ in [:32] do
      match ← (c2.recv? 4096).block with
      | none => break
      | some ch =>
        if ch.isEmpty then break
        hsBuf := hsBuf ++ ch
        if (findHeaderEnd hsBuf).isSome then break
    let hsStr := (String.fromUTF8? hsBuf).getD ""
    if (hsStr.splitOn "101").length <= 1 then
      let _ ← c2.shutdown.block
      return .error s!"CDP WebSocket upgrade failed: {hsStr}"
    -- Send masked RFC 6455 text frame (mask key = 0x11, 0x22, 0x33, 0x44)
    let payload := "{\"id\":1,\"method\":\"Accessibility.getFullAXTree\"}".toUTF8
    let mask : Array UInt8 := #[0x11, 0x22, 0x33, 0x44]
    let mut frame := ByteArray.empty
    frame := frame.push 0x81 -- FIN + text opcode
    frame := frame.push (UInt8.ofNat (0x80 ||| payload.size))
    for m in mask do frame := frame.push m
    for i in [:payload.size] do
      frame := frame.push (payload.get! i ^^^ mask[i % 4]!)
    let _ ← (c2.send frame).block
    -- Read RFC 6455 server frames (supports multi-frame fragmentation & skips unsolicited CDP events
    -- until the complete message containing `"id":1` and `"nodes"` arrives!)
    let mut rawBuf : ByteArray := ByteArray.empty
    let mut curMsg : ByteArray := ByteArray.empty
    let mut foundAx : Option String := none
    for _ in [:256] do
      if foundAx.isSome then break
      -- Try to consume one complete frame from `rawBuf`
      let frameInfo? : Option (Bool × Nat × Nat) :=
        if rawBuf.size < 2 then none
        else
          let fin := ((rawBuf.get! 0).toNat &&& 0x80) != 0
          let len7 := (rawBuf.get! 1).toNat &&& 0x7F
          if len7 < 126 then
            if rawBuf.size >= 2 + len7 then some (fin, 2, 2 + len7) else none
          else if len7 == 126 then
            if rawBuf.size < 4 then none
            else
              let plen := ((rawBuf.get! 2).toNat <<< 8) ||| (rawBuf.get! 3).toNat
              if rawBuf.size >= 4 + plen then some (fin, 4, 4 + plen) else none
          else
            if rawBuf.size < 10 then none
            else
              let plen :=
                ((rawBuf.get! 6).toNat <<< 24) ||| ((rawBuf.get! 7).toNat <<< 16) |||
                ((rawBuf.get! 8).toNat <<< 8) ||| (rawBuf.get! 9).toNat
              if rawBuf.size >= 10 + plen then some (fin, 10, 10 + plen) else none
      match frameInfo? with
      | some (fin, bodyStart, frameEnd) =>
        let opcode := (rawBuf.get! 0).toNat &&& 0x0F
        let chunk := rawBuf.extract bodyStart frameEnd
        rawBuf := rawBuf.extract frameEnd rawBuf.size
        if opcode == 0x1 || opcode == 0x0 then
          curMsg := curMsg ++ chunk
          if fin then
            let msgStr := (String.fromUTF8? curMsg).getD ""
            curMsg := ByteArray.empty
            if (msgStr.splitOn "\"nodes\"").length > 1 then
              foundAx := some msgStr
        else if opcode == 0x8 then
          break
      | none =>
        match ← (c2.recv? 65536).block with
        | none => break
        | some ch =>
          if ch.isEmpty then break
          rawBuf := rawBuf ++ ch
    let _ ← c2.shutdown.block
    match foundAx with
    | some axJson => pure (.ok axJson)
    | none => .error s!"CDP Accessibility.getFullAXTree returned no valid AXTree message (buffered {rawBuf.size} B)"
  catch e =>
    pure (.error s!"CDP TCP error: {e}")

/-- One capture entry for a single-boot batched Chromium WebGPU session. -/
structure BatchCaptureSpec where
  sceneId     : Nat
  viewId      : Nat
  frameIdx    : Nat := 0
  shot        : Bool := true
  canaryLabel : String := ""

/-- Output of a single-boot batched Chromium WebGPU session (`report`, per-index RGBA, per-index CDP AXTree). -/
structure BatchCaptureResult where
  report  : String
  rgbaMap : Std.HashMap Nat ByteArray
  axMap   : Std.HashMap Nat String

/-- Awaits `prom` with `timeoutMs` using instant `IO.Promise` wakeup (0 ms polling latency). -/
private def awaitPromiseTimeout (prom : IO.Promise (Option String)) (timeoutMs : Nat) : IO (Option String) := do
  let watchdog ← IO.asTask do
    let ticks := (timeoutMs + 49) / 50
    for _ in [:ticks] do
      if ← prom.isResolved then
        break
      IO.sleep 50
    prom.resolve none
  let res := prom.result!.get
  let _ := watchdog
  pure res

/-- Drives ONE headless Chrome session against a batched list of captures (`?batch=...`),
    sharing WASM boot, WebGPU device, and all 5 compiled Epoch 2 WGSL pipelines across every capture
    with synchronous CDP `Accessibility.getFullAXTree` snapshots at `idx=0` and canary entries. -/
def runChromiumBatch (specs : List BatchCaptureSpec) (queryCdpAx : Bool := false)
    (perfMode : Bool := false) (timeoutMs : Nat := 25000) : IO (Except String BatchCaptureResult) := do
  let some chrome ← findChromiumBin
    | return .error "Chromium/Google Chrome not found on this host"
  let reportProm ← IO.Promise.new
  let rgbaRef ← IO.mkRef (none : Option ByteArray)
  let batchRgbaRef ← IO.mkRef ({} : Std.HashMap Nat ByteArray)
  let batchAxRef ← IO.mkRef ({} : Std.HashMap Nat String)
  let cdpPortRef ← IO.mkRef (0 : UInt16)
  let fetchAx? : Option (IO (Except String String)) :=
    if queryCdpAx then some (do fetchCdpAxTree (← cdpPortRef.get)) else none
  let cb : ServerCallbacks := { reportProm, rgbaRef, batchRgbaRef, batchAxRef, fetchAx? }
  let (port, stopServer) ← spawnCoopServer 0 512 (some cb)
  let cdpPort : UInt16 := if port < 55000 then port + 4000 else port - 4000
  cdpPortRef.set cdpPort
  let res ←
    try
      let batchStr := String.intercalate ";" (specs.map fun s =>
        s!"{s.sceneId},{s.viewId},{s.frameIdx},{if s.shot then 1 else 0},{s.canaryLabel}")
      let perfFlag := if perfMode then "&perf=1" else ""
      let axFlag := if queryCdpAx then "&ax=1" else ""
      let url := s!"http://127.0.0.1:{port}/index.gen.html?report=1&batch={batchStr}{axFlag}{perfFlag}"
      let mut args : Array String := #[
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu-sandbox",
        "--enable-unsafe-webgpu",
        "--window-size=640,480"
      ]
      if queryCdpAx then
        args := args.push s!"--remote-debugging-port={cdpPort}"
        args := args.push "--remote-allow-origins=*"
      if System.Platform.isOSX then
        args := args.push "--use-angle=metal"
      else
        args := args.push "--enable-features=Vulkan"
      if perfMode then
        args := args.push "--enable-dawn-features=allow_unsafe_apis"
      args := args.push url
      let child ← IO.Process.spawn {
        cmd := chrome
        args := args
        stdin := .null
        stdout := .null
        stderr := .null
      }
      let innerRes ←
        try
          match ← awaitPromiseTimeout reportProm timeoutMs with
          | none =>
            pure (Except.error s!"headless Chromium batch timed out after {timeoutMs} ms waiting for /__wrela_report")
          | some rep =>
            let rgbaMap ← batchRgbaRef.get
            let axMap ← batchAxRef.get
            pure (Except.ok { report := rep, rgbaMap, axMap })
        finally
          try
            child.kill
            let _ ← child.wait
            pure ()
          catch _ => pure ()
      pure innerRes
    finally
      stopServer
  pure res

/-- Drives headless Chrome against the pure-Lean COOP/COEP server, waits up to `timeoutMs` via
    instant `IO.Promise` wakeup for `POST /__wrela_report` (and optional `POST /__wrela_rgba`),
    queries real CDP `Accessibility.getFullAXTree` when `queryCdpAx := true`, cleanly kills
    Chrome, and shuts down the TCP accept loop before returning. -/
def runChromiumSession (sceneId viewId : Nat) (captureRgba : Bool) (perfMode : Bool := false)
    (timeoutMs : Nat := 15000) (frameIdx : Nat := 0) (canaryLabel? : Option String := none)
    (queryCdpAx : Bool := false) : IO (Except String (String × Option ByteArray × Option String)) := do
  let some chrome ← findChromiumBin
    | return .error "Chromium/Google Chrome not found on this host"
  let reportProm ← IO.Promise.new
  let rgbaRef ← IO.mkRef (none : Option ByteArray)
  let batchRgbaRef ← IO.mkRef ({} : Std.HashMap Nat ByteArray)
  let batchAxRef ← IO.mkRef ({} : Std.HashMap Nat String)
  let cb : ServerCallbacks := { reportProm, rgbaRef, batchRgbaRef, batchAxRef, fetchAx? := none }
  let (port, stopServer) ← spawnCoopServer 0 256 (some cb)
  let cdpPort : UInt16 := if port < 55000 then port + 4000 else port - 4000
  let res ←
    try
      let perfFlag := if perfMode then "&perf=1" else ""
      let shotFlag := if captureRgba then "&shot=1" else ""
      let frameFlag := if frameIdx > 0 then s!"&frame={frameIdx}" else ""
      let canaryFlag := match canaryLabel? with | some c => s!"&canary={c}" | none => ""
      let url := s!"http://127.0.0.1:{port}/index.gen.html?scene={sceneId}&view={viewId}&report=1{shotFlag}{perfFlag}{frameFlag}{canaryFlag}"
      let mut args : Array String := #[
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu-sandbox",
        "--enable-unsafe-webgpu",
        "--window-size=640,480"
      ]
      if queryCdpAx then
        args := args.push s!"--remote-debugging-port={cdpPort}"
        args := args.push "--remote-allow-origins=*"
      if System.Platform.isOSX then
        args := args.push "--use-angle=metal"
      else
        args := args.push "--enable-features=Vulkan"
      if perfMode then
        args := args.push "--enable-dawn-features=allow_unsafe_apis"
      args := args.push url
      let child ← IO.Process.spawn {
        cmd := chrome
        args := args
        stdin := .null
        stdout := .null
        stderr := .null
      }
      let innerRes ←
        try
          match ← awaitPromiseTimeout reportProm timeoutMs with
          | none =>
            pure (Except.error s!"headless Chromium timed out after {timeoutMs} ms waiting for /__wrela_report")
          | some rep =>
            let rgba ← rgbaRef.get
            let ax? ←
              if queryCdpAx then
                match ← fetchCdpAxTree cdpPort with
                | .ok axJson => pure (some axJson)
                | .error e => pure (some s!"CDP_ERROR:{e}")
              else pure none
            pure (Except.ok (rep, rgba, ax?))
        finally
          try
            child.kill
            let _ ← child.wait
            pure ()
          catch _ => pure ()
      pure innerRes
    finally
      stopServer
  pure res

/-- Validates all Stage 2 Chromium WebGPU/V8/AudioWorklet/CDP AXTree invariants on a report. -/
def validateChromiumReport (rep : String) (ax? : Option String) (checkAx : Bool)
    (canaryLabel? : Option String := none) : Except String Unit :=
  if (rep.splitOn "\"ok\":true").length <= 1 then
    .error s!"chromium boot reported error:\n{rep}"
  else if (rep.splitOn "\"epoch\":2").length <= 1 then
    .error s!"chromium report missing Epoch 2 marker:\n{rep}"
  else if (rep.splitOn "\"lruCycles\":10000").length <= 1 then
    .error s!"chromium deck.wasm self-test missing lruCycles=10000:\n{rep}"
  else if (rep.splitOn "\"wtz3Ok\":true").length <= 1 || (rep.splitOn "\"aotGateOk\":true").length <= 1 ||
          (rep.splitOn "\"aotSimBenchOk\":true").length <= 1 then
    .error s!"chromium deck.wasm WTZ3/AOT-gate/SIM-bench self-test failed:\n{rep}"
  else if (rep.splitOn "\"wreelVerified\":true").length <= 1 || (rep.splitOn "\"aotTickOk\":true").length <= 1 ||
          (rep.splitOn "\"lastAotTick\":0,").length > 1 || (rep.splitOn "\"lastSimWord\":0,").length > 1 then
    .error s!"chromium .wreel v2 verification or non-zero AOT WASM tick/SIM execution failed:\n{rep}"
  else if (rep.splitOn "\"crossBoundaryOk\":true").length <= 1 then
    .error s!"chromium cross-boundary DeckOracle<->V8<->Dawn check failed:\n{rep}"
  else if (rep.splitOn "\"workletReady\":true").length <= 1 then
    .error s!"chromium AudioWorklet script not verified:\n{rep}"
  else if (rep.splitOn "\"gpuErrors\":0").length <= 1 then
    .error s!"chromium WebGPU validation errors detected:\n{rep}"
  else if (rep.splitOn "\"perSceneWgslCnt\":0").length <= 1 then
    .error s!"chromium per-scene WGSL compile detected (must be 0):\n{rep}"
  else if (rep.splitOn "\"visbufPasses\":1").length <= 1 then
    .error s!"chromium renderVisbuf pass did not execute:\n{rep}"
  else if (rep.splitOn "\"wgslCompiled\":5").length <= 1 || (rep.splitOn "\"rendered\":true").length <= 1 then
    .error s!"chromium WebGPU did not compile+render all 5 Epoch 2 WGSL modules:\n{rep}"
  else if checkAx then
    match ax? with
    | none => .error "chromium CDP Accessibility.getFullAXTree missing"
    | some axStr =>
      if axStr.startsWith "CDP_ERROR:" then
        .error s!"chromium CDP {axStr}"
      else if (axStr.splitOn "\"button\"").length <= 1 ||
              (axStr.splitOn "\"textbox\"").length <= 1 ||
              (axStr.splitOn "\"slider\"").length <= 1 ||
              (axStr.splitOn "\"status\"").length <= 1 then
        .error "chromium CDP Accessibility.getFullAXTree missing required ARIA roles"
      else match canaryLabel? with
      | some cLbl =>
        if (axStr.splitOn cLbl).length <= 1 then
          .error s!"chromium CDP Accessibility.getFullAXTree missing canary label '{cLbl}'"
        else .ok ()
      | none => .ok ()
  else .ok ()

/-- Runs headless Chromium against the pure-Lean COOP/COEP server to verify live V8 `deck.wasm`,
    `modal16.wasm`, Core WebGPU 1.0 `deck_*.wgsl` compilation & render (with `pushErrorScope`),
    real CDP `Accessibility.getFullAXTree`, cross-boundary oracle parity, and optional PNG shot. -/
def runChromiumCheck (sceneId viewId : Nat) (outPng? : Option String) (perfMode : Bool := false)
    (canaryLabel? : Option String := none) : IO UInt32 := do
  let checkAx := outPng?.isNone || canaryLabel?.isSome
  match ← runChromiumSession sceneId viewId outPng?.isSome perfMode 15000 0 canaryLabel? checkAx with
  | .error msg =>
    IO.eprintln s!"FAIL chromium: {msg}"
    return 1
  | .ok (rep, rgba?, ax?) =>
    match validateChromiumReport rep ax? checkAx canaryLabel? with
    | .error e =>
      IO.eprintln s!"FAIL {e}"
      return 1
    | .ok () => pure ()
    match outPng? with
    | some pngPath =>
      match rgba? with
      | none =>
        IO.eprintln "FAIL shot: GPU framebuffer readback missing"
        return 1
      | some rgba =>
        let expectedLen := 640 * 360 * 4
        if rgba.size != expectedLen then
          IO.eprintln s!"FAIL shot: unexpected RGBA size {rgba.size} (expected {expectedLen})"
          return 1
        let pngBytes := encodePng { width := 640, height := 360, pixels := rgba }
        IO.FS.writeBinFile pngPath pngBytes
        match inspectPngHeader pngBytes with
        | some (w, h) =>
          IO.println s!"PASS shot: {pngPath} ({w}x{h}, {pngBytes.size} B PNG from live WebGPU litSlab)"
          return 0
        | none =>
          IO.eprintln s!"FAIL invalid PNG header written to {pngPath}"
          return 1
    | none =>
      IO.println s!"PASS web-check: headless Chromium V8 Epoch 2 deck.wasm (10k LRU+WTZ3+AOT tick+.wreel v2 verified) + modal16 + WebGPU 5/5 WGSL (0 per-scene compiles, visbuf+0 errors) + CDP Accessibility.getFullAXTree OK (scene={sceneId} view={viewId})"
      return 0

end Wrela.Impl.Cli.BrowserServer
