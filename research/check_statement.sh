#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
deps=$(realpath "${1:?Pass the absolute path of the clean build directory}")
test -s "$deps/EdgeFinal.olean"
source lean_env.sh
export LEAN_PATH="$deps:$LEAN_PATH"
python3 research/check_statement.py
report=$(lean -j1 -DwarningAsError=true StatementCheck.lean) || { echo "$report" >&2; exit 1; }
printf '%s\n' "$report"
test "$report" = "'checkedPC657' depends on axioms: [propext, Classical.choice, Quot.sound]"
python3 research/statement_controls.py
