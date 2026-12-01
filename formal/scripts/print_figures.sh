#!/usr/bin/env bash
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# Print a program's generated module ROOT.Figures from its program, parameters, field table and
# figure choices (GordieHoweNative/Language/FiguresPrint.lean).
#
#   scripts/print_figures.sh ROOT OUT
#
# Run from formal/. ROOT is the program's generated module prefix, for example
# GordieHoweCerts.Generated.MLDSA44.Emulated.ROMParams; OUT is the file to write, for example
# GordieHoweCerts/Generated/MLDSA44/Emulated/ROMParams/Figures.lean. The script writes a driver
# that imports ROOT.Program, ROOT.Params, ROOT.FieldTable, ROOT.Choices and the printer, and runs
# it with `scripts/lake.sh lean`, which builds the imports if needed and loads their compiled
# code. The driver does not import ROOT.Data, which imports the printed module. The printer writes
# OUT through a temporary file and a rename. Exit 0 on success; nonzero with a message on stderr
# otherwise.
set -euo pipefail

if [ $# -ne 2 ]; then
  echo "usage: scripts/print_figures.sh ROOT OUT" >&2
  exit 2
fi
root=$1
out=$2
case "$root" in
  *.Generated.*) ;;
  *)
    echo "print_figures: ROOT must name a generated program (…Generated.<Program>): $root" >&2
    exit 2
    ;;
esac
# The generated modules' namespace: GordieHowe.Generated.<Program>.
ns="GordieHowe.Generated.${root#*.Generated.}"
case "$out" in
  /*) out_abs=$out ;;
  *) out_abs="$PWD/$out" ;;
esac
mkdir -p "$(dirname "$out_abs")"

dir=.lake/figures-print
mkdir -p "$dir"
driver=$(mktemp "$dir/Print_XXXXXX.lean")
trap 'rm -f "$driver"' EXIT
cat > "$driver" <<EOF
import $root.Program
import $root.Params
import $root.FieldTable
import $root.Choices
import GordieHoweNative.Language.FiguresPrint

#eval GordieHowe.FiguresPrint.printFigures "$root" "$ns" "$out_abs"
  $ns.Program.program $ns.Params.params $ns.fieldTable $ns.choices
EOF

log=$(mktemp "$dir/Print_XXXXXX.log")
status=0
"$(dirname "$0")/lake.sh" lean "$driver" > "$log" 2>&1 || status=$?
if [ "$status" -ne 0 ] || grep -qE "(^|: )error" "$log"; then
  echo "print_figures: the printer failed for $root (exit $status):" >&2
  tail -n 40 "$log" >&2
  rm -f "$log"
  exit 1
fi
rm -f "$log"
if [ ! -f "$out_abs" ]; then
  echo "print_figures: the printer wrote no $out" >&2
  exit 1
fi
