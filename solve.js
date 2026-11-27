// Dependency-free ES module entrypoint for makefun-diff 1.0.0 (V17).
import core from './core.cjs';
import fb from './fallback.cjs';

export const run = fb.run;
export const runCasesJsonBuffer = core.runCasesJsonBuffer;
export const runCasesJsonFile = core.runCasesJsonFile;
export const runCasesJsonFileToFile = core.runCasesJsonFileToFile;
export const getWasmCore = core.getWasmCore;
