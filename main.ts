const { readFileSync, writeFileSync } = require('node:fs');
const { setFlagsFromString } = require('node:v8');

// Tune V8 for short-lived CPU-timed WASM execution: disable background JS/WASM
// compiler & GC threads so all CPU goes directly into Liftoff SIMD128 execution.
setFlagsFromString(
  '--no-incremental-marking --no-concurrent-recompilation --no-turbofan --no-maglev ' +
  '--no-concurrent-sparkplug --no-concurrent-marking --no-concurrent-sweeping ' +
  '--no-concurrent-minor-ms-marking --no-concurrent-array-buffer-sweeping ' +
  '--no-wasm-tier-up --no-wasm-dynamic-tiering --wasm-lazy-compilation --wasm-num-compilation-tasks=1',
);

const { run, runCasesJsonFile } = require('./core.cjs');

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const casesPath = `${INPUT_DIR}/cases.json`;
const outPath = `${OUTPUT_DIR}/answers.json`;

const fastOut = runCasesJsonFile(casesPath);
if (fastOut !== null) {
  writeFileSync(outPath, fastOut);
} else {
  const cases = JSON.parse(readFileSync(casesPath, 'utf8'));
  const answers = new Array(cases.length);
  for (let i = 0; i < cases.length; i++) {
    answers[i] = run(cases[i].input);
  }
  writeFileSync(outPath, JSON.stringify(answers));
}
