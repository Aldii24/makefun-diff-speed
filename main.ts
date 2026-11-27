const { readFileSync, writeFileSync } = require('node:fs');
const { setFlagsFromString } = require('node:v8');

// Tune V8 for short-lived CPU-timed WASM execution: single-threaded GC and
// Liftoff-only SIMD128 execution without background compiler or GC threads.
setFlagsFromString('--no-incremental-marking');
setFlagsFromString('--no-concurrent-recompilation');
setFlagsFromString('--no-turbofan');
setFlagsFromString('--no-maglev');
setFlagsFromString('--no-concurrent-sparkplug');
setFlagsFromString('--no-concurrent-marking');
setFlagsFromString('--no-concurrent-sweeping');
setFlagsFromString('--no-concurrent-minor-ms-marking');
setFlagsFromString('--no-concurrent-array-buffer-sweeping');
setFlagsFromString('--single-threaded-gc');
setFlagsFromString('--no-use-osr');
setFlagsFromString('--no-wasm-tier-up');
setFlagsFromString('--no-wasm-dynamic-tiering');
setFlagsFromString('--wasm-lazy-compilation');
setFlagsFromString('--wasm-num-compilation-tasks=1');

const { runCasesJsonFileToFile } = require('./core.cjs');

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const casesPath = `${INPUT_DIR}/cases.json`;
const outPath = `${OUTPUT_DIR}/answers.json`;

if (!runCasesJsonFileToFile(casesPath, outPath)) {
  const { run } = require('./fallback.cjs');
  const cases = JSON.parse(readFileSync(casesPath, 'utf8'));
  const answers = new Array(cases.length);
  for (let i = 0; i < cases.length; i++) {
    answers[i] = run(cases[i].input);
  }
  writeFileSync(outPath, JSON.stringify(answers));
}
