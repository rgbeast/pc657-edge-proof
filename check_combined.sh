#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./lean_env.sh
lean --version
out=.lake/pc657
mkdir -p "$out"
export LEAN_PATH="$out:$LEAN_PATH"
lean -j"${LEAN_JOBS:-2}" -DwarningAsError=true submission/Solution.lean
