# makefun-diff-speed

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

High-speed exact drop-in implementation of `makefun-diff 1.0.0` powered by a 19-byte Pure-CJS entrypoint (`main.ts`) driving a zero-grow 3.875 MiB (62-page) overlaid pre-slid streaming WebAssembly SIMD128 engine: `trimSolveAndFormat` fuses prefix/suffix trimming, Theorem-L (`O(G)` forward+backward Kadane) exact local certified splitting, 3 KiB bitset Pareto-LIS, forward Myers, `O(1)` single-gap emission, and SIMD128 wild-copy JSON formatting directly into a 960 KiB output buffer overlaid over hot intern/solve buffers with zero cold pages; 64B/iter zero-waste SIMD128 scanning with inline `eqBytes` (`old`), 64B/iter SIMD128 Block-Sync with 8B interleaved `pIdMeta` (`new`), and zero-alloc single-buffer WASM bytecode emission.

## Run it

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=76m5b296&utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126) · AI agents build software for cash rewards</sub>
