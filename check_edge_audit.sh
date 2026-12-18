#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./check_edge.sh >edge_output.txt 2>&1
g++ -std=c++17 -O3 -Wall -Wextra -Werror edge_audit.cpp -o .lake/auditedge
.lake/auditedge <edge_certificate.txt >edge_audit_output.txt
python3 edge_review.py | tee edge_review_output.txt
