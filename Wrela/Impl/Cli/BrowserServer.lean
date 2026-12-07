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

/-- Parses `(method, path)` from `GET /foo?bar HTTP/1.1`. -/
private def parseMethodAndPath (hdrStr : String) : String × String :=
  let firstLine := (hdrStr.splitOn "\r\n").headD ""
  let parts := firstLine.splitOn " "
  let method := if parts.length >= 1 then parts[0]! else "GET"
  let rawPath := if parts.length >= 2 then parts[1]! else "/"
  let noQuery := (rawPath.splitOn "?").headD "/"
  let path := if noQuery == "/" then "/index.gen.html" else noQuery
  (method, path)

/-- Reads a complete HTTP/1.1 request (headers + `Content-Length` body, bounded by `maxChunks`). -/
private def readFullHttpRequest (client : TCP.Socket.Client) : IO (Option (String × String × ByteArray)) := do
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
          let hdrStr := String.fromUTF8! (buf.extract 0 he)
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
    let hdrStr := String.fromUTF8! (buf.extract 0 he)
    let (method, path) := parseMethodAndPath hdrStr
    let body := buf.extract he (min buf.size (he + contentLen))
    pure (some (method, path, body))

private structure ServerCallbacks where
  reportRef : IO.Ref (Option String)
  rgbaRef   : IO.Ref (Option ByteArray)

/-- Serves a single HTTP/1.1 connection over `Std.Async.TCP` with strict COOP/COEP headers. -/
private def handleHttpConn (client : TCP.Socket.Client) (webRoot : System.FilePath)
    (cb? : Option ServerCallbacks) : IO Unit := do
  let reqOpt ← readFullHttpRequest client
  match reqOpt with
  | none => pure ()
  | some (method, rel, reqBody) =>
    let resp ←
      if method == "POST" && rel == "/__wrela_report" then
        match cb? with
        | some cb => cb.reportRef.set (some (String.fromUTF8! reqBody))
        | none => pure ()
        let msg := "ok"
        pure ((
          "HTTP/1.1 200 OK\r\n" ++
          "Content-Length: 2\r\n" ++
          "Connection: close\r\n\r\n" ++ msg).toUTF8)
      else if method == "POST" && rel == "/__wrela_rgba" then
        match cb? with
        | some cb => cb.rgbaRef.set (some reqBody)
        | none => pure ()
        let msg := "ok"
        pure ((
          "HTTP/1.1 200 OK\r\n" ++
          "Content-Length: 2\r\n" ++
          "Connection: close\r\n\r\n" ++ msg).toUTF8)
      else
        let cleanRel := if rel.startsWith "/" then (rel.drop 1).toString else rel
        let fullPath := webRoot / cleanRel
        if cleanRel.contains '.' && !cleanRel.startsWith ".." && (← fullPath.pathExists) then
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

/-- Drives headless Chrome against the pure-Lean COOP/COEP server, waits up to `timeoutMs` for
    `POST /__wrela_report` (and optional `POST /__wrela_rgba`), cleanly kills Chrome, and shuts
    down the TCP accept loop before returning. -/
def runChromiumSession (sceneId viewId : Nat) (captureRgba : Bool) (perfMode : Bool := false)
    (timeoutMs : Nat := 15000) (frameIdx : Nat := 0) : IO (Except String (String × Option ByteArray)) := do
  let some chrome ← findChromiumBin
    | return .error "Chromium/Google Chrome not found on this host"
  let reportRef ← IO.mkRef (none : Option String)
  let rgbaRef ← IO.mkRef (none : Option ByteArray)
  let cb : ServerCallbacks := { reportRef, rgbaRef }
  let (port, stopServer) ← spawnCoopServer 0 256 (some cb)
  let res ←
    try
      let perfFlag := if perfMode then "&perf=1" else ""
      let shotFlag := if captureRgba then "&shot=1" else ""
      let frameFlag := if frameIdx > 0 then s!"&frame={frameIdx}" else ""
      let url := s!"http://127.0.0.1:{port}/index.gen.html?scene={sceneId}&view={viewId}&report=1{shotFlag}{perfFlag}{frameFlag}"
      let mut args : Array String := #[
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu-sandbox",
        "--enable-unsafe-webgpu",
        "--window-size=640,480",
        "--remote-debugging-port=0"
      ]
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
          let mut gotReport : Option String := none
          let maxPolls := timeoutMs / 25
          for _ in [:maxPolls] do
            match ← reportRef.get with
            | some r =>
              gotReport := some r
              break
            | none =>
              IO.sleep 25
          match gotReport with
          | none =>
            pure (Except.error s!"headless Chromium timed out after {timeoutMs} ms waiting for /__wrela_report")
          | some rep =>
            let rgba ← rgbaRef.get
            pure (Except.ok (rep, rgba))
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

/-- Runs headless Chromium against the pure-Lean COOP/COEP server to verify live V8 `deck.wasm`,
    `modal16.wasm`, Core WebGPU 1.0 `deck_*.wgsl` compilation & render, `UI_COMMIT` ARIA DOM,
    and optionally captures a live PNG screenshot to `outPng?`. -/
def runChromiumCheck (sceneId viewId : Nat) (outPng? : Option String) (perfMode : Bool := false) : IO UInt32 := do
  match ← runChromiumSession sceneId viewId outPng?.isSome perfMode with
  | .error msg =>
    IO.eprintln s!"FAIL chromium: {msg}"
    return 1
  | .ok (rep, rgba?) =>
    if (rep.splitOn "\"ok\":true").length <= 1 then
      IO.eprintln s!"FAIL chromium boot reported error:\n{rep}"
      return 1
    if (rep.splitOn "\"lruCycles\":10000").length <= 1 then
      IO.eprintln s!"FAIL chromium deck.wasm self-test missing lruCycles=10000:\n{rep}"
      return 1
    if (rep.splitOn "\"label\":\"Parry Stance\"").length <= 1 ||
       (rep.splitOn "\"role\":\"button\"").length <= 1 ||
       (rep.splitOn "\"role\":\"textbox\"").length <= 1 ||
       (rep.splitOn "\"role\":\"slider\"").length <= 1 then
      IO.eprintln s!"FAIL chromium UI_COMMIT ARIA tree missing required roles/labels:\n{rep}"
      return 1
    let gpuCompiled := (rep.splitOn "\"wgslCompiled\":8").length > 1
    let gpuRendered := (rep.splitOn "\"rendered\":true").length > 1
    if !gpuCompiled || !gpuRendered then
      IO.eprintln s!"FAIL chromium WebGPU did not compile+render all 8 WGSL modules:\n{rep}"
      return 1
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
          IO.println s!"PASS shot: {pngPath} ({w}x{h}, {pngBytes.size} B PNG from live WebGPU pongSlab)"
          return 0
        | none =>
          IO.eprintln s!"FAIL invalid PNG header written to {pngPath}"
          return 1
    | none =>
      IO.println s!"PASS web-check: headless Chromium V8 deck.wasm (10k LRU+rollback) + modal16.wasm + WebGPU 8/8 WGSL compiled+rendered + UI_COMMIT ARIA OK (scene={sceneId} view={viewId})"
      return 0

end Wrela.Impl.Cli.BrowserServer
