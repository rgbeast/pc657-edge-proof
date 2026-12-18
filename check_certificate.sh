#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror strip_certificate.cpp -o .lake/strip_certificate
.lake/strip_certificate
python3 local_check.py
