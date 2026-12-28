#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p logs
lean --version | tee logs/toolchain.log
lake --version | tee -a logs/toolchain.log
lake build 2>&1 | tee BUILD.log
lake env lean Audit.lean 2>&1 | tee AXIOMS.log
lake env lean BinaryAudit.lean 2>&1 | tee BINARY.log
lake env lean TernaryAudit.lean 2>&1 | tee TERNARY.log
lake env lean QutritAudit.lean 2>&1 | tee QUTRIT.log

lake env lean TernaryNineAudit.lean 2>&1 | tee TERNARY-NINE.log
