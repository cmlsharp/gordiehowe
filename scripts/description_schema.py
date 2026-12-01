#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Write or check the description records' schema the C++ emitter's lint reads.

The schema is every field of every structure of the Lean description types
(formal/GordieHoweNative/Language/RealizedProgram.lean up to the program record, and
ProofParams.lean), one line per field, `Record.field` or `Record.field := default`, as the string
constant of lib/gordiehowe/compiler/description_schema.h. The emitter's tests hold every line
against the emitter's decision for the field (lib/gordiehowe/compiler/description_fields.h): a
field with a Lean default needs a printing rule, a field without one is always printed, and a line
with no decision fails.

Without --check the header is rewritten; with --check a difference fails.
"""

import argparse
from pathlib import Path
import re
import sys

SOURCES = ("GordieHoweNative/Language/RealizedProgram.lean",
           "GordieHoweNative/Language/ProofParams.lean")
# The program record is the last description record of its file: the structures after it are
# proof objects.
LAST = "RealizedProgram"
# Records the emitter prints with other fields than the Lean types have yet, which the Lean types
# take with the tree that carries this header: the record's name, the fields the Lean types have
# now (anything else fails, so the entry goes when the Lean has the new record) and the fields
# printed.
REPLACED = {
    "EvalNums": (("rate", "blockEnc", "s", "a", "t", "blinding", "nu", "first"),
                 ("N", "k", "s", "t")),
}

HEADER = '''// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the fields of the Lean description records, one per line
// (`Record.field`, with ` := default` when Lean defaults it). Written by
// scripts/description_schema.py from the Lean types; do not edit.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_SCHEMA_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_SCHEMA_H_

namespace proofs::gordiehowe::compiler {

inline constexpr char kDescriptionSchema[] = R"schema(
%s)schema";

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_SCHEMA_H_
'''


def fields(text):
    """The (record, field, default or None) triples of TEXT's structures, in order."""
    result = []
    record = None
    doc = False
    for line in text.split("\n"):
        if doc:
            doc = "-/" not in line
            continue
        stripped = line.strip()
        if stripped.startswith("/-") and "-/" not in stripped:
            doc = True
            continue
        if stripped.startswith(("/-", "--")) or not stripped:
            continue
        start = re.match(r"structure (\S+)", line)
        if start:
            record = start.group(1).split(".")[-1]
            continue
        if not line.startswith("  ") or stripped.startswith("deriving"):
            if record == LAST:
                return result
            record = None
            continue
        field = re.match(r"  ([A-Za-z_][A-Za-z0-9_']*) : (.*)$", line)
        if record and field:
            default = field.group(2).split(" := ", 1)
            result.append((record, field.group(1), default[1] if len(default) == 2 else None))
    return result


def schema(formal):
    lines = []
    for source in SOURCES:
        for record, field, default in fields((formal / source).read_text()):
            lines.append(f"{record}.{field}" + (f" := {default}" if default is not None else ""))
    if not lines:
        raise RuntimeError("no structure found")
    for record, (old, new) in REPLACED.items():
        have = [line for line in lines if line.startswith(record + ".")]
        if have != [f"{record}.{field}" for field in old]:
            raise RuntimeError(f"{record} is not the record REPLACED expects: remove its entry")
        at = lines.index(have[0])
        lines[at:at + len(have)] = [f"{record}.{field}" for field in new]
    return HEADER % "".join(line + "\n" for line in lines)


def main(argv=None):
    root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--formal", type=Path, default=root / "formal")
    parser.add_argument("--header", type=Path,
                        default=root / "lib/gordiehowe/compiler/description_schema.h")
    parser.add_argument("--check", action="store_true", help="compare only; a difference fails")
    args = parser.parse_args(argv)
    try:
        text = schema(args.formal)
    except (OSError, RuntimeError) as error:
        print(f"FAIL: {error}")
        return 1
    if args.check:
        if not args.header.is_file() or args.header.read_text() != text:
            print(f"FAIL: {args.header} is not the schema of the Lean types")
            return 1
        return 0
    args.header.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
