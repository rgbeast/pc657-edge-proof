#!/usr/bin/env bash
# After check_refined.sh, build a family or individual packed right wings.
set -euo pipefail
cd "$(dirname "$0")/.."
source ./lean_env.sh
out=.lake/wing
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/.lake/pc657:$LEAN_PATH"
h=${1:?pass 2 or 3 for the middle degree}
shift
[[ $h == 2 || $h == 3 ]]
if (( $# == 0 )); then
  read -r -a ids <<<"$(PYTHONPATH=. python3 research/generate_wing.py "$h" list)"
  [[ ${#ids[@]} == 15 ]]
  set -- "${ids[@]}" all
fi
for z in "$@"; do
  if [[ $z == all ]]; then
    name=EdgeWing${h}All
  else
    [[ $z =~ ^[0-9]+$ ]]
    PYTHONPATH=. python3 -u research/wing_blocks.py "$h" "$z"
    continue
  fi
  PYTHONPATH=. python3 research/generate_wing.py "$h" "$z" >"$out/$name.lean"
  echo "Checking $name"
  lean -j1 -DwarningAsError=true --root="$out" -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1 || { head -25 "$out/$name.log"; exit 1; }
  tail -1 "$out/$name.log"
done
