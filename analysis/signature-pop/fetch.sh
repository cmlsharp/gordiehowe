#!/usr/bin/env bash
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
#
# Downloads the NIST round-3 additional-signature submission packages that
# docs/signature-pop.md pins, checks each archive's SHA-256, and extracts
# each into a directory of its own:
#
#   analysis/signature-pop/fetch.sh REFS_DIR
#
# REFS_DIR/zips holds the archives and REFS_DIR/src/<scheme> the extracted
# packages. An archive whose digest differs from the pin is an error, and
# nothing of it is extracted.
set -euo pipefail

refs="${1:?usage: fetch.sh REFS_DIR}"
base="https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents"
# scheme | archive (URL-encoded) | SHA-256
packages="
uov|UOV-R3.zip|13a1c0e9b3c17022c79e611f27e1210471d7ee0a65b4df6cccb872e8b115c7b9
mayo|MAYO.zip|aeadab9e7a9262bf43a1b763f49043cae842bb3179fd0d7c4f067b72eeb16eeb
snova|SNOVA_Round3.zip|93f36a50f816a7222290e4b5f66b4086fe5c16e84d2d0e2bef4afd0cfaf18b15
qr_uov|QR_UOV%20-%20Round3.zip|268a3990d37b84d64e423587157bfdb45a966302f39bbfae7f6095436bfc3423
faest|FAEST_round3.zip|cd3d2228db4244a825e8931daf90c1ca6f795184339358f1b32c4f14fd64bc48
mqom|mqom3_submission_package.zip|e01f8e53bba57d9e355f3f524e6d88eb868092fd47cb36611686ae703b8aeb92
sdith|sdith3_submission_package.zip|3eedaba7c968096634754e9013ce5c50cbeacda33a43355f8a20985b06d34dc5
sqisign|sqisign.zip|c2136c49a103f94b69e1a79b3385ad087184b0daee08954ad6807e860edf2261
"
sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}
mkdir -p "$refs/zips" "$refs/src"
echo "$packages" | while IFS='|' read -r scheme archive pin; do
  [ -n "$scheme" ] || continue
  zip="$refs/zips/$scheme.zip"
  if [ ! -s "$zip" ]; then
    curl -sS -L --fail --retry 3 -o "$zip" "$base/$archive"
  fi
  got="$(sha256 "$zip")"
  if [ "$got" != "$pin" ]; then
    echo "$scheme: SHA-256 $got, pinned $pin" >&2
    exit 1
  fi
  if [ ! -d "$refs/src/$scheme" ]; then
    mkdir "$refs/src/$scheme"
    unzip -q "$zip" -d "$refs/src/$scheme"
  fi
  echo "$scheme: $pin"
done

# HQC-KEM is not in the NIST round: its reference implementation is the
# project's repository at the release the HQC proof targets.
hqc_commit=06567ccbad10580d78dd7863b15d23f41076d57f  # v5.1.0, 2026-10-26
if [ ! -d "$refs/src/hqc/hqc" ]; then
  mkdir -p "$refs/src/hqc"
  git clone -q https://gitlab.com/pqc-hqc/hqc.git "$refs/src/hqc/hqc"
fi
git -C "$refs/src/hqc/hqc" checkout -q "$hqc_commit"
echo "hqc: $(git -C "$refs/src/hqc/hqc" rev-parse HEAD)"
