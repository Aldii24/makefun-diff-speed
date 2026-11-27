import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';

// Tune V8 for short-lived CPU-timed execution: keep Maglev + Liftoff fast path
// while disabling background JS/WASM compiler threads that burn extra CPU time.
setFlagsFromString('--no-incremental-marking');
setFlagsFromString('--no-concurrent-recompilation');
setFlagsFromString('--no-turbofan');
setFlagsFromString('--no-concurrent-sparkplug');
setFlagsFromString('--no-wasm-tier-up');
setFlagsFromString('--no-wasm-dynamic-tiering');
setFlagsFromString('--wasm-lazy-compilation');
setFlagsFromString('--wasm-num-compilation-tasks=1');

const { run, runCasesJsonFile } = (await import(new URL('./solve.js', import.meta.url).href)) as {
  run: (input: { old: string; new: string }) => string;
  runCasesJsonFile: (filePath: string) => Uint8Array | null;
};

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const casesPath = join(INPUT_DIR, 'cases.json');

const fastOut = runCasesJsonFile(casesPath);
if (fastOut !== null) {
  writeFileSync(join(OUTPUT_DIR, 'answers.json'), fastOut);
} else {
  const cases = JSON.parse(readFileSync(casesPath, 'utf8')) as {
    id: string;
    input: { old: string; new: string };
  }[];
  const answers: string[] = new Array(cases.length);
  for (let i = 0; i < cases.length; i++) {
    answers[i] = run(cases[i]!.input);
  }
  writeFileSync(join(OUTPUT_DIR, 'answers.json'), JSON.stringify(answers));
}
