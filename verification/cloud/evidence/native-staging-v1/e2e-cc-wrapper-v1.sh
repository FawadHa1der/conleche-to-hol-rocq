#!/bin/sh
exec /workspace/.proof-native/native-tools/lean/lean-4.37.0-nightly-2026-10-20-linux/bin/clang --no-default-config -isystem /workspace/.proof-native/native-tools/lean/lean-4.37.0-nightly-2026-10-20-linux/include/clang "$@"
