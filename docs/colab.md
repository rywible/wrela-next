# Colab operations

Run all builds, tests, performance checks, renders and gates on Google Colab with `tools/colab`. Edit files locally only. No task needs local `cargo`, local `wrela`, local `wrela-sim` or a local GPU.

## GPU selection and binary cache

- `tools/colab` selects GPUs in this order: `L4`, `T4:high-mem`, `T4`.
- Change the order with `--gpu SPEC` or `WRELA_COLAB_GPU`.
- `tools/colab` caches Linux `wrela`, `wrela-host` and `wrela-sim` binaries in `~/.wrela/colab/bin-cache/<sha>/`. A new VM restores cached binaries in seconds.

## Shared swarm broker

Use the shared broker for daily work and when multiple agents run at the same time. One broker shares one Colab L4 (12 vCPUs, 53 GB RAM, 24 GB VRAM) across many local worktrees over one SSH tunnel.

- Each worktree gets an isolated remote workspace (`/tmp/wrela-work/<wt-id>/`) materialized from content-addressed source deltas via hardlinks.
- Multiple worktrees run builds, tests and `wrela-sim` in parallel across bounded CPU slots while sharing global pipeline, constant and test caches on the L4.
- GPU frames stay serialized on one GPU lock with per-worktree `scene_key` isolation.
- `toolchain/` Rust edits stay isolated: when a worktree's `toolchain/` hash differs from the shared broker, run experimental compiler builds in that worktree's direct session (`tools/colab up`, `tools/colab run`) so they do not overwrite the shared broker binaries.

| Action | Command |
| --- | --- |
| Start the broker manually | `tools/colab broker start --gpu L4,T4:high-mem,T4 --workers 1` |
| Check broker status | `tools/colab broker status` |
| Test multiple clients | `tools/colab swarm-test --clients 10` |
| Stop the broker | `tools/colab broker stop` |

`tools/colab dev`, `tools/colab test`, `tools/colab cost` and `tools/colab swarm-test` start the shared broker automatically if it is not running (or restart it if Colab evicted its VM). Set `WRELA_COLAB_AUTO_START=0` to disable auto-start. The broker stops idle Colab VMs automatically after `--idle-mins` minutes (default: 90, or `WRELA_COLAB_IDLE_MINS`).

## Fast inner loop

Run `tools/colab dev` for fast edit checks on the broker. It syncs only changed source files, runs `wrela daemon build`, runs a warm 1-frame GPU hot-swap and can run 9-GPU `wrela-sim` prediction in one remote request. It defaults to `SCENE 21` (`CANARY`).

| Goal | Command |
| --- | --- |
| Run the default canary frame | `tools/colab dev` |
| Save the rendered frame | `tools/colab dev -o out.png` |
| Simulate FPS on all 9 GPUs | `tools/colab dev --tally --sim` |
| Settle the store and time passes | `tools/colab dev --settle --timestamps --serial` |
| Select scene, view or size | `tools/colab dev --scene 13 --view 1 --size 1280x720` |

## Tests and performance checks

All tests and performance checks run on the broker when it is active (or on a direct session when it is not).

| Goal | Command |
| --- | --- |
| Run layers, unit tests and CPU micro-judge | `tools/colab test [pkg ...]` |
| Compare static shader cost | `tools/colab cost --diff old/manifest.json new/manifest.json` |
| Simulate all 9 GPU profiles | `tools/colab cost --sim <build-dir> [--tally-log <stderr.log>]` |
| Calibrate simulator from dataset | `tools/colab cost --calibrate --manifest <manifest.json> --dataset tools/machines/calibration/dataset.json --write-cal tools/machines/calibration/global_cal.json` |

Machine profiles live in `tools/machines/`.

How to test performance:

- **Static changes:** Run `tools/colab cost --diff` on the broker CPU. It needs no GPU.
- **Dynamic shader and layout changes:** Capture one `--tally` run on Colab (`tools/colab dev --tally --sim`). `--tally` records 9 hardware-independent counters per pass (including per-warp 64-byte and 128-byte memory coalescing and texture coherence) that do not vary across GPUs. `wrela-sim` replays that capture on CPU in under 1 ms to predict all 9 target GPUs, including AoS vs SoA layout effects and Barrier-DAG overlap.
- **Real GPU timing:** Run real GPU timings on Colab after backend changes, after large shader register changes (`WRELA_PIPELINE_STATS=1`), for calibration updates or for final `tools/gate` checks.

## Direct session commands

Use a direct session for `toolchain/` Rust builds, full judges, shots or custom commands on Colab. Each worktree gets its own session name (`wrela-<hash>`). Change it with `--session NAME` or `WRELA_COLAB_SESSION`.

| Action | Command |
| --- | --- |
| Start or wake a session | `tools/colab up` |
| Sync local files to Colab | `tools/colab sync` |
| Run Rust builds or tests on Colab | `tools/colab run -- cargo test --release -p wrela-sim` |
| Render a shot to a local PNG (via broker) | `tools/colab shot --scene 21 --view 0 -o shot.png` |
| Run a raw `wrela-host` command | `tools/colab gpu <wrela-host args...>` |
| Run default judge steps | `tools/colab judge` |
| Run selected judge steps | `tools/colab judge --only layers,tests,audit,kinds,light` |
| Run specific light judge cases | `tools/colab judge --only light --light-case lights,candle` |
| Run the full gate on Colab | `tools/colab run -- ./tools/gate` |
| Run a command and pull outputs | `tools/colab run --pull remote.png:local.png -- <cmd...>` |
| Copy a file from Colab | `tools/colab pull <remote_path> [local_path]` |
| Open a Colab shell | `tools/colab ssh` |

Pass `--validate` to `tools/colab shot` or `tools/colab gpu` to enable Vulkan validation layers. Pass `--full` or `--uncached-light` to `tools/colab judge` when required.

## Shutdown

- **Shared broker:** Leave the shared broker warm between prompts during a work session so every agent keeps 1-second turnaround. It stops its Colab VM automatically after 90 minutes idle (`WRELA_COLAB_IDLE_MINS`). To stop it immediately when you finish for the day, run `tools/colab broker stop`.
- **Direct sessions:** Stop isolated direct sessions (`tools/colab up`) when their work ends with `tools/colab down` (or `tools/colab down --all` for all sessions).
- **Check active sessions:** Run `tools/colab status`.
