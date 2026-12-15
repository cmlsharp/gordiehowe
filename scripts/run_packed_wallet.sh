#!/usr/bin/env bash
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
# From the repository root, nix develop -c scripts/run_packed_wallet.sh --rounds
# builds the benchmark, checks the memory plan, produces the packet and
# verifies the saved file in a second process. See --help for runner flags.
set -euo pipefail
cd "$(dirname "$0")/.."
runner=analysis/aggregation/run_packed_wallet.py
if [[ " $* " == *" --help "* ]]; then
  exec python3 "$runner" --help
fi
build="${BUILD_DIR:-build}"
cmake -S lib -B "$build" -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_CXX_FLAGS="${BUILD_CXXFLAGS--march=native}"
cmake --build "$build" --target aggregation_issued_bench -j"${BUILD_JOBS:-2}"
exec python3 "$runner" --bench "$build/bench/aggregation_issued_bench" "$@"
