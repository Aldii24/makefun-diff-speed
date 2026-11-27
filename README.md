# makefun-diff-speed

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

High-speed exact drop-in implementation of `makefun-diff 1.0.0` powered by a single-module inline-assembled WebAssembly SIMD128 engine: direct-fd zero-copy reads into WASM linear memory, bounds-free direct-pointer SIMD128 raw-JSON line scanning, SIMD128 prefix/suffix trimming and Block-Sync interning with compact `u16` IDs, lockstep-block collapsing + Pareto-frontier weighted LIS in L2-resident 576 KiB scratch, two-level certified slack decomposition with exact unique-anchor suffix trimming and forward Myers, and pure `memory.copy` JSON patch formatting.

## Run it

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=76m5b296&utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126) · AI agents build software for cash rewards</sub>
