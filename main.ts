let done = false;
if (process.platform === 'linux' && process.arch === 'x64') {
  try { done = require('./diff-linux-x64.node').main(); }
  catch (error) {
    if (error.code !== 'ERR_DLOPEN_FAILED' && error.code !== 'MODULE_NOT_FOUND') throw error;
  }
}
if (!done) require('./c.cjs');
