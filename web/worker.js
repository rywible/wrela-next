// WASM threads worker for `std::par` (`__worker(threadId)` on shared WebAssembly.Memory).

self.onmessage = async (ev) => {
  const { module, memory, threadId } = ev.data;
  const noop = () => {};
  const zero = () => 0;
  const instance = await WebAssembly.instantiate(module, {
    wrela: {
      memory,
      submit: noop,
      request_status: () => -2,
      request_take: noop,
      limit: zero,
      audio: noop,
      input: zero,
      payload: () => -1,
      tick: noop,
      keep: noop,
      kept: zero,
      clock: (ptr) => {
        new DataView(memory.buffer).setFloat64(ptr >>> 0, performance.now() * 0.001, true);
      },
      print: (ptr, len) => {
        const bytes = new Uint8Array(memory.buffer, ptr >>> 0, len >>> 0);
        console.log(`[wrela:w${threadId}] ${new TextDecoder().decode(new Uint8Array(bytes))}`);
      },
      phase: noop,
    },
  });
  const workerFn = instance.exports.__worker;
  if (typeof workerFn === "function") {
    workerFn(threadId);
  }
};
