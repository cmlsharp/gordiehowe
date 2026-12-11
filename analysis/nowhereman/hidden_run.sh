#!/usr/bin/env bash
# Result 1's test on the hidden-w1 variant, and the model gap of the c-only
# score.  Run inside a shell that provides g++ and OpenSSL >= 3.5, after
# run.sh (it reuses run.sh's seed selection and calibrations, so the
# thresholds are fixed before the test samples are drawn):
#   bash ./hidden_run.sh
# Environment: THREADS (default 48), SCALE (divides every N), OUT (default
# results).  Writes OUT/<44|65|87>/hidden/ and OUT/hidden_env.txt.
set -euo pipefail
cd "$(dirname "$0")"
T=${THREADS:-48}
SCALE=${SCALE:-1}
OUT=${OUT:-results}

g++ -O2 -std=c++17 -Wall -Wextra -pthread nm_attack.cc -lcrypto -o nm_attack
{
  date -u
  openssl version
  g++ --version | head -1
  echo "threads $T scale $SCALE"
} > "$OUT/hidden_env.txt"

# The test sizes of run.sh.
declare -A N_BEST=([44]=6000000 [65]=40000000 [87]=12000000)
declare -A N_FIX=([44]=12000000 [65]=100000000 [87]=24000000)
NPAIRS=400
NCHAL=200000

field() { awk -v k="$2" '{for (i = 1; i < NF; i++) if ($i == k) print $(i + 1)}' "$1" | tail -1; }

for p in 44 65 87; do
  d="$OUT/$p/hidden"
  mkdir -p "$d"
  ./nm_attack --param "$p" selftest 1000 > "$d/selftest.txt"
  best=$(field "$OUT/$p/select.txt" best_seed)
  for seed in "$best" 0; do
    if [[ $seed == 0 ]]; then n=$((N_FIX[$p] / SCALE)); else n=$((N_BEST[$p] / SCALE)); fi
    th=$(field "$OUT/$p/calib_seed$seed.txt" theta)
    ./nm_attack --param "$p" --threads "$T" testhidden "$seed" "$th" "$n" \
      > "$d/test_seed$seed.txt" 2> "$d/test_seed$seed.log"
    [[ $best == 0 ]] && break
  done
  ./nm_attack --param "$p" --threads "$T" gapc $((NPAIRS / SCALE)) "$NCHAL" > "$d/gapc.txt"
done
grep -h -E '^(testhidden|gapc|RESULT|aux|selftest)' "$OUT"/*/hidden/*.txt > "$OUT/hidden_summary.txt"
echo "done $(date -u)" >> "$OUT/hidden_env.txt"
