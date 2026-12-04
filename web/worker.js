// WASM threads worker for `std::par` (`__worker(threadId)` on shared WebAssembly.Memory).
// Mirrors the ABI trap & clock protocol in `toolchain/abi/src/memory.rs`.

const THREADS = 11;
const THREAD_BLOCKS = 0x11_0000;
const THREAD_BLOCK_SIZE = 8192;
const THREAD_BLOCKS_END = THREAD_BLOCKS + THREADS * THREAD_BLOCK_SIZE;
const JOB_DONE = 20;
const JOB_FAILED = 24;
const JOB_DONE_FAILED = 0x8000_0000;
const RUNNING = 32;

const TASK_SLOTS = 0x12_8000;
const TASK_SLOT_COUNT = 256;
const TASK_SLOT_SIZE = 16;
const TASK_SLOTS_END = TASK_SLOTS + TASK_SLOT_COUNT * TASK_SLOT_SIZE;
const SLOT_STATE = 0;
const SLOT_THREAD = 12;
const SLOT_FAILED = 5;

const KERNEL_WORK_LIMIT = 1 << 20;

self.onmessage = async (ev) => {
  const { module, memory, threadId, startEpochMs, limits, kernelWorks } = ev.data;
  const noop = () => {};
  const zero = () => 0;
  const limitFn = (idx) => {
    const u = idx >>> 0;
    if (u >= KERNEL_WORK_LIMIT) {
      const p = u - KERNEL_WORK_LIMIT;
      return kernelWorks && p < kernelWorks.length ? (kernelWorks[p] >>> 0) : 0xffff_ffff;
    }
    return limits && u < limits.length ? (limits[u] >>> 0) : 0;
  };
  const originMs = typeof startEpochMs === "number" ? startEpochMs : performance.timeOrigin;

  const instance = await WebAssembly.instantiate(module, {
    wrela: {
      memory,
      submit: noop,
      request_status: () => -2,
      request_take: noop,
      limit: limitFn,
      audio: noop,
      input: zero,
      payload: () => -1,
      tick: noop,
      keep: noop,
      kept: zero,
      clock: (ptr) => {
        const elapsedSec = Math.max(0, (performance.timeOrigin + performance.now() - originMs) * 0.001);
        new DataView(memory.buffer).setFloat64(ptr >>> 0, elapsedSec, true);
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
    try {
      workerFn(threadId);
    } catch (err) {
      // Follow toolchain/abi/src/memory.rs trap protocol so the waiting thread wakes & aborts
      // cleanly instead of hanging forever.
      console.error(`[wrela:w${threadId}] worker trapped:`, err);
      try {
        const i32 = new Int32Array(memory.buffer);
        const myBlock = THREAD_BLOCKS + threadId * THREAD_BLOCK_SIZE;
        const running = Atomics.load(i32, (myBlock + RUNNING) >> 2) >>> 0;
        if (running >= THREAD_BLOCKS && running < THREAD_BLOCKS_END) {
          Atomics.store(i32, (running + JOB_FAILED) >> 2, (threadId + 1) | 0);
          Atomics.or(i32, (running + JOB_DONE) >> 2, JOB_DONE_FAILED | 0);
          Atomics.notify(i32, (running + JOB_DONE) >> 2, 1);
        } else if (running >= TASK_SLOTS && running < TASK_SLOTS_END) {
          Atomics.store(i32, (running + SLOT_THREAD) >> 2, threadId | 0);
          Atomics.store(i32, (running + SLOT_STATE) >> 2, SLOT_FAILED);
          Atomics.notify(i32, (running + SLOT_STATE) >> 2, 1);
        }
      } catch (notifyErr) {
        console.error(`[wrela:w${threadId}] failed to signal trap:`, notifyErr);
      }
    }
  }
};
