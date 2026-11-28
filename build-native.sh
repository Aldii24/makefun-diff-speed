#!/bin/sh
set -eu
: "${WABT:?set WABT to the WABT 1.0.42 installation}"
: "${SIMDE:?set SIMDE to the SIMDe v0.8.2 source root}"
: "${NODE_INCLUDE:?set NODE_INCLUDE to the Node header directory}"
build=$(mktemp -d)
trap 'rm -f "$build/engine.wasm" "$build/engine.c" "$build/engine.h" "$build/layout.h"; rmdir "$build"' EXIT
cd "$(dirname "$0")"
node build-engine.cjs "$build"
"$WABT/bin/wasm2c" "$build/engine.wasm" --module-name engine -o "$build/engine.c"
# CC may name a compiler plus a subcommand (e.g. "zig cc").
${CC:-cc} -std=gnu11 -O3 -fPIC -shared -fvisibility=hidden -ffunction-sections -fdata-sections \
  -Wl,--gc-sections -DWASM_RT_MEMCHECK_BOUNDS_CHECK=1 -DWASM_RT_SKIP_SIGNAL_RECOVERY=1 \
  -DWASM_RT_STACK_DEPTH_COUNT=1 -I"$NODE_INCLUDE" -I"$WABT/include" -I"$SIMDE" -I"$build" \
  native.c "$build/engine.c" "$WABT/share/wabt/wasm2c/wasm-rt-impl.c" -s -o diff-linux-x64.node
