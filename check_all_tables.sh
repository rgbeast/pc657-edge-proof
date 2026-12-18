#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
g++ -std=c++17 -O3 -Wall -Wextra -Werror -DPC657_ALL_TABLES -fsanitize=undefined -fno-sanitize-recover=all edge_certificate.cpp -o .lake/all-tables
.lake/all-tables <edge_certificate.txt
