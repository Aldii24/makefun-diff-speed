// Generate the same module and scratch layout used by the portable implementation.
const fs = require('node:fs');
const vm = require('node:vm');
const path = require('node:path');
const core = require('./c.cjs');
const dir = process.argv[2];
const source = fs.readFileSync(path.join(__dirname, 'c.cjs'), 'utf8');
const emit = vm.compileFunction(source + '\nreturn buildWasmBinary(JSON_WASM_FUNCS, JSON_WASM_TYPES, JSON_WASM_EXPORTS, INIT_PAGES);', ['require', 'module']);
fs.writeFileSync(path.join(dir, 'engine.wasm'), emit(require, { exports: {} }));

const limits = { SLOTS: 48000, CHANGES: 4096, CTX: 64, META: 320 };
let start = 4096;
function reserve(name, bytes) {
  limits[name] = start;
  start += Math.ceil(bytes / 64) * 64;
}
reserve('START_A', (limits.SLOTS + 6) * 4);
reserve('START_B', (limits.SLOTS + 6) * 4);
const changes = Array.from({length: 4}, (_, i) => {
  reserve('CH_' + i, limits.CHANGES * 4);
  return limits['CH_' + i];
});
reserve('HUNKS', (2 * limits.CHANGES + 4) * 4);
reserve('IDS_A', (limits.SLOTS + 6) * 2);
reserve('IDS_B', (limits.SLOTS + 6) * 2);
reserve('ID_META', (limits.SLOTS + 6) * 8);
reserve('WORK', 2 * 1024 * 1024);
reserve('OUTPUT', 2 * 1024 * 1024);
limits.OUT_CAP = 2 * 1024 * 1024;
limits.RAW = Math.ceil(start / 65536) * 65536;
core.ensureWasmMem(limits.RAW);
core.packCtxLayout(limits.CTX, limits.ID_META, limits.SLOTS, limits.WORK, ...changes,
  4096, limits.CHANGES, 250, limits.IDS_A, limits.IDS_B, limits.START_A, limits.START_B, limits.HUNKS, limits.RAW);
const ctx = core.getViews().i32.slice(limits.CTX / 4, limits.CTX / 4 + 60);
const enums = Object.entries(limits).map(([k,v]) => k + ' = ' + v);
fs.writeFileSync(path.join(dir, 'layout.h'), 'enum { ' + enums.join(', ') + ' };\nstatic const uint32_t context[60] = {' + ctx.join(',') + '};\n');
