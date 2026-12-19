#!/usr/bin/env bash
# Rebuild from a clean project tree using the included certificate generators.
set -euo pipefail
cd "$(dirname "$0")"
bash check_analytic.sh
bash check_refined.sh
source ./lean_env.sh
python3 research/resume_kernel.py resume
bash research/link_kernel.sh
bash research/check_single_closed.sh
for part in base shared center layers final; do
  bash research/check_intrinsic.sh "$part"
done
python3 research/pack_kernel.py
