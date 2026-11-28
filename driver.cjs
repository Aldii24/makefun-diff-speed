let done = false;
if (process.platform === 'linux' && process.arch === 'x64') {
  try {
    const run = require('./diff-linux-x64.node');
    done = run((process.env.MAKEFUN_INPUT_DIR ?? '/input') + '/cases.json',
               (process.env.MAKEFUN_OUTPUT_DIR ?? '/output') + '/answers.json');
  } catch (err) {
    if (err.code !== 'ERR_DLOPEN_FAILED' && err.code !== 'MODULE_NOT_FOUND') throw err;
  }
}
if (!done) require('./c.cjs');
