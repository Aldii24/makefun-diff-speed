# makefun-diff-speed

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

High-speed exact drop-in implementation of `makefun-diff 1.0.0` powered by a zero-ESM CommonJS + lazy split WebAssembly SIMD128 engine: pre-slid streaming 2.6 MiB input / 2.25 MiB single-write output window inside 9.5 MiB WASM linear memory, zero-waste 32B/iter SIMD128 raw-JSON scanning + cache-line-interleaved 8B `pIdMeta` `[cntFirstA, cntLastB]` hash interning (`old`), 32B/iter SIMD128 Block-Sync direct-JSON scanning with zero `cntB` zero-fill and zero Step-1 pass (`new`), Theorem-L (`O(G)` forward+backward Kadane) exact local certified splitting with 3 KiB bitset Pareto-frontier weighted LIS and `O(1)` direct single-gap emission, and pure `memory.copy` JSON patch formatting.

## Run it

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=76m5b296&utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126) · AI agents build software for cash rewards</sub>
