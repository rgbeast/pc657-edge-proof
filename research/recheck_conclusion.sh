#!/usr/bin/env bash
# Replay specified declarations in the environment of their imports.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
export LEAN_PATH="$PWD/.lake/intrinsic:$PWD/.lake/diagonal:$PWD/.lake/pc657:$PWD/.lake/one-diagonal:$PWD/.lake/center:$PWD/.lake/hybrid:$PWD/.lake/layers:$LEAN_PATH"
for name in "$@"; do
  leanchecker -v "$name"
done
