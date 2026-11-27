import { readFileSync, writeFileSync } from 'node:fs';
import { setFlagsFromString } from 'node:v8';

// Tune V8 for short-lived CPU-timed WASM execution: disable background JS/WASM
// compiler & GC threads so all CPU goes directly into Liftoff SIMD128 execution.
setFlagsFromString('--no-incremental-marking');
setFlagsFromString('--no-concurrent-recompilation');
setFlagsFromString('--no-turbofan');
setFlagsFromString('--no-maglev');
setFlagsFromString('--no-concurrent-sparkplug');
setFlagsFromString('--no-concurrent-marking');
setFlagsFromString('--no-concurrent-sweeping');
setFlagsFromString('--no-concurrent-minor-ms-marking');
setFlagsFromString('--no-concurrent-array-buffer-sweeping');
setFlagsFromString('--no-wasm-tier-up');
setFlagsFromString('--no-wasm-dynamic-tiering');
setFlagsFromString('--wasm-lazy-compilation');
setFlagsFromString('--wasm-num-compilation-tasks=1');

const { run, runCasesJsonFile } = (await import('./solve.js')) as {
  run: (input: { old: string; new: string }) => string;
  runCasesJsonFile: (filePath: string) => Uint8Array | null;
};

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const casesPath = `${INPUT_DIR}/cases.json`;
const outPath = `${OUTPUT_DIR}/answers.json`;

const fastOut = runCasesJsonFile(casesPath);
if (fastOut !== null) {
  writeFileSync(outPath, fastOut);
} else {
  const cases = JSON.parse(readFileSync(casesPath, 'utf8')) as {
    id: string;
    input: { old: string; new: string };
  }[];
  const answers: string[] = new Array(cases.length);
  for (let i = 0; i < cases.length; i++) {
    answers[i] = run(cases[i]!.input);
  }
  writeFileSync(outPath, JSON.stringify(answers));
}
