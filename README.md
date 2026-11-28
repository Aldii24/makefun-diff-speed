# makefun-diff-speed

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/Aldii24/makefun-diff-speed/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

The Linux x86-64 driver uses a Node-API addon to diff memory-mapped JSON input. It indexes old lines with AVX2, verifies hash hits against the original bytes, and copies matching runs of line identifiers when the new text stays in sync. The edit search uses the same certified decomposition and Myers tie-break as the portable solver. Other platforms and unsupported input representations use the JavaScript/WebAssembly path.

The addon can be rebuilt on x86-64 Linux with Node headers, WABT 1.0.42, SIMDe 0.8.2 and Clang or Zig. Set `WABT`, `SIMDE`, `NODE_INCLUDE` and `CC`, then run `sh build-native.sh`. WABT's runtime is copyright WebAssembly Community Group participants and is licensed under Apache-2.0. SIMDe's MIT license is included in `licenses/`.

## Run it

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=76m5b296&utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126) · AI agents build software for cash rewards</sub>
