#!/usr/bin/env bash
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
#
# Builds gen_fixture.c against the unmodified reference implementations
# that fetch.sh extracted and writes one fixture per parameter set: a fresh
# key pair, the message 00 01 .. (MSG_BYTES bytes, default 32) and its
# signature, opened and negative-checked by the reference verifier.
#
#   analysis/signature-pop/make_fixtures.sh REFS_DIR OUT_DIR [SCHEME...]
#
# Needs a C compiler (CC, default cc) and OpenSSL's headers and libcrypto
# (OPENSSL_PREFIX, default from pkg-config or Homebrew). The keys come from
# each package's own randombytes, so two runs give different fixtures; the
# fixtures the tests use are checked in beside them.
set -euo pipefail

refs="$(cd -- "${1:?usage: make_fixtures.sh REFS_DIR OUT_DIR [SCHEME...]}" && pwd)"
mkdir -p "${2:?usage: make_fixtures.sh REFS_DIR OUT_DIR [SCHEME...]}"
out="$(cd -- "$2" && pwd)"
shift 2
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cc="${CC:-cc}"
msg_bytes="${MSG_BYTES:-32}"
ssl="${OPENSSL_PREFIX:-}"
if [ -z "$ssl" ]; then
  if command -v pkg-config >/dev/null && pkg-config --exists libcrypto; then
    ssl="$(pkg-config --variable=prefix libcrypto)"
  elif [ -d /opt/homebrew/opt/openssl@3 ]; then
    ssl=/opt/homebrew/opt/openssl@3
  else
    ssl=/usr
  fi
fi
schemes="${*:-uov}"
work="$refs/build"
mkdir -p "$work"

build_uov() {
  local src="$refs/src/uov/UOV-R3/Reference_Implementation" v
  mkdir -p "$work/uov"
  for v in Ip Ip_pkc Is_pkc III_pkc V_pkc; do
    "$cc" -O2 -std=c99 -w -I"$src/$v" -I"$src/nistkat" -I"$ssl/include" \
      "$here/gen_fixture.c" "$src/$v"/*.c -L"$ssl/lib" -lcrypto \
      -o "$work/uov/gen_$v"
    "$work/uov/gen_$v" "$out/uov_$v.bin" "$msg_bytes"
  done
}

build_mayo() {
  local src="$refs/src/mayo/MAYO/Reference_Implementation" v target os
  case "$(uname -m)" in
    arm64|aarch64) target=TARGET_ARM64 ;;
    x86_64) target=TARGET_AMD64 ;;
    *) target=TARGET_OTHER ;;
  esac
  case "$(uname -s)" in
    Darwin) os=TARGET_OS_MAC ;;
    *) os=TARGET_OS_UNIX ;;
  esac
  mkdir -p "$work/mayo"
  for v in 1 2 3 5; do
    "$cc" -O2 -std=c11 -w -DENABLE_PARAMS_DYNAMIC -DMAYO_BUILD_TYPE_REF \
      -D"$target" -D"$os" -DGH_SMLEN_T=size_t \
      -I"$src/include" -I"$src/src" -I"$src/src/common" -I"$src/src/generic" \
      -I"$src/src/mayo_$v" "$here/gen_fixture.c" \
      "$src/src/mayo.c" "$src/src/params.c" "$src/src/arithmetic.c" \
      "$src/src/mayo_$v/api.c" "$src/src/common/randombytes_system.c" \
      "$src/src/common/aes_c.c" "$src/src/common/aes128ctr.c" \
      "$src/src/common/fips202.c" "$src/src/common/mem.c" \
      -o "$work/mayo/gen_$v"
    "$work/mayo/gen_$v" "$out/mayo_$v.bin" "$msg_bytes"
  done
}

# SNOVA's randombytes is the NIST DRBG, which the harness does not seed, so
# its key pair and salt are the same on every run.
build_snova() {
  local src="$refs/src/snova/SNOVA_Round3/Reference_Implementation" v
  mkdir -p "$work/snova"
  for v in I_K I_B I_S I_B_AES III_B V_B; do
    "$cc" -O2 -std=c11 -w -DSNOVA_REF=1 -I"$src/SNOVA_$v" \
      -DGH_SMLEN_T='unsigned long long' -include "$src/SNOVA_$v/rng.h" \
      "$here/gen_fixture.c" "$src/SNOVA_$v/snova_ref.c" \
      "$src/SNOVA_$v/symmetric_ref.c" "$src/SNOVA_$v/sign.c" \
      "$src/SNOVA_$v/rng.c" "$src/SNOVA_$v/aes.c" -o "$work/snova/gen_$v"
    "$work/snova/gen_$v" "$out/snova_$v.bin" "$msg_bytes"
  done
}

# QR-UOV. The reference calls explicit_bzero, which macOS does not declare;
# the define below replaces it there and changes nothing the verifier reads.
# The last fixture signs the message 58 59 .. under a fresh key; with the
# key the checked-in fixture has, its hash stream has two bytes that
# rejection sampling replaces and one that it skips. A regenerated fixture
# has another key, so scan seeds (qruov_host.h's hash_stream) for such a
# message.
build_qruov() {
  local src="$refs/src/qr_uov/QR_UOV - Round3/Reference_Implementation/ref"
  local cfg param aes name
  mkdir -p "$work/qruov"
  for cfg in 1q127L3:1:aes 1q127L3:0:shake 1q127L10:1:aes 3q127L3:1:aes \
             5q127L3:1:aes; do
    param="${cfg%%:*}"; name="${cfg##*:}"; aes="${cfg#*:}"; aes="${aes%%:*}"
    "$cc" -O2 -w -DQRUOV_PARAM_"$param" -DPRG_IS_AES="$aes" \
      '-Dexplicit_bzero(p,n)=memset((p),0,(n))' -I"$src" -I"$ssl/include" \
      -DGH_SMLEN_T='unsigned long long' -include "$src/rng.h" \
      "$here/gen_fixture.c" "$src/sign.c" "$src/qruov_common.c" \
      "$src/qrop.c" "$src/rng.c" "$src/prg.c" "$src/prim.c" "$src/linsys.c" \
      "$src/qruov.c" -L"$ssl/lib" -lcrypto -o "$work/qruov/gen_${param}_$name"
    "$work/qruov/gen_${param}_$name" "$out/qruov_${param}_$name.bin" \
      "$msg_bytes"
  done
  "$work/qruov/gen_1q127L3_aes" "$out/qruov_1q127L3_aes_rej.bin" \
    "$msg_bytes" 58
}

# HQC-KEM (gen_kem_fixture.c). The reference includes x86 intrinsics
# headers, so this recipe runs on x86-64 only.
build_hqc() {
  local src="$refs/src/hqc/hqc" v
  mkdir -p "$work/hqc"
  for v in 1 3 5; do
    "$cc" -O2 -w -march=native -I"$src/src/common/hqc-$v" \
      -I"$src/src/ref/hqc-$v" -I"$src/src/ref" -I"$src/src/common" \
      -I"$src/lib/fips202" "$here/gen_kem_fixture.c" "$src"/src/common/*.c \
      "$src"/src/ref/*.c "$src/lib/fips202/fips202.c" -o "$work/hqc/gen_$v"
    "$work/hqc/gen_$v" "$out/hqc_$v.bin"
  done
}

# MQOM v3. The package's Makefile selects its field, cipher and Keccak
# back ends for the host, so the recipe copies a set's directory to the
# work tree (the reference sources stay untouched), builds the copy with
# that Makefile, the harness and the package's NIST DRBG as extra sources,
# and links the objects the Makefile lists. The DRBG is not seeded, so the
# key pair, the salt and the tree seed are the same on every run; the
# second fixture signs a 200-byte message (two SHAKE128 blocks) under the
# same key.
build_mqom() {
  local src="$refs/src/mqom/submission_package_v3/Reference_Implementation" v dir
  mkdir -p "$work/mqom"
  for v in cat1_gf16_fast_ct; do
    dir="$work/mqom/$v"
    rm -rf "$dir"
    cp -R "$src/mqom3_$v" "$dir"
    cp "$here/gen_fixture.c" "$dir/gen_fixture.c"
    make -C "$dir" CC="$cc" EXTRA_SRC="gen_fixture.c generator/rng.c" \
      EXTRA_CFLAGS="-w -I$ssl/include" all >"$dir/make.log" 2>&1
    (cd "$dir" && "$cc" \
      $(make --no-print-directory CC="$cc" \
          EXTRA_SRC="gen_fixture.c generator/rng.c" \
          EXTRA_CFLAGS="-w -I$ssl/include" print_objects | head -1) \
      sha3/libhash.a -L"$ssl/lib" -lcrypto -o gen_fixture)
    "$dir/gen_fixture" "$out/mqom_$v.bin" "$msg_bytes"
    "$dir/gen_fixture" "$out/mqom_${v}_long.bin" 200 91
  done
}

# FAEST v3 (round 3). Every parameter-set directory holds the whole
# reference; the sources are built as its Makefile builds them (OpenSSL for
# AES, the bundled Keccak), with the package's own randomness.c.
build_faest() {
  local src="$refs/src/faest/nist_submission_round3/Reference_Implementation" v
  mkdir -p "$work/faest"
  for v in em_128f 128f em_128s 128s; do
    "$cc" -O2 -std=gnu11 -w -DNDEBUG -DHAVE_OPENSSL -DFAEST_EXPORT= \
      -I"$src/faest_$v" -I"$src/faest_$v/sha3" -I"$ssl/include" \
      "$here/gen_fixture.c" "$src/faest_$v"/*.c "$src/faest_$v"/sha3/*.c \
      -L"$ssl/lib" -lcrypto -o "$work/faest/gen_$v"
    "$work/faest/gen_$v" "$out/faest_$v.bin" "$msg_bytes"
  done
}

# SDitH v3 (SD-in-the-Head 3). One source tree per parameter set, all
# portable C. randombytes is the NIST DRBG of the package's KAT generator,
# which the harness does not seed, so the key pair, the salt and the root
# seed are the same on every run. glibc's __always_inline is not defined on
# macOS; the define below supplies it there and changes nothing else.
build_sdith() {
  local root="$refs/src/sdith/submission_package/Reference_Implementation" v
  local src inline=()
  case "$(uname -s)" in
    Darwin) inline=('-D__always_inline=inline __attribute__((always_inline))') ;;
  esac
  mkdir -p "$work/sdith"
  for v in cat1_fast cat1_fast_cipherpow cat1_short cat1_short_cipherpow; do
    src="$root/$v"
    "$cc" -O2 -w -DNDEBUG -DONLY_REF_IMPLEMENTATION "${inline[@]}" \
      -I"$src/src" -I"$src/lib/aes" -I"$src/lib/sha3" \
      -I"$src/lib/sha3/opt64" -I"$src/generator" -I"$ssl/include" \
      "$here/gen_fixture.c" "$src/generator/sign.c" "$src/generator/rng.c" \
      "$src"/src/*.c "$src/lib/aes/rijndael256.c" \
      "$src/lib/aes/aes_ansi_littleendian_ref.c" \
      "$src/lib/aes/aes128_ctrle_special_ref.c" \
      "$src/lib/aes/rijndael256_ctrle_special_ref.c" \
      "$src/lib/sha3/KeccakHash.c" "$src/lib/sha3/KeccakSponge.c" \
      "$src/lib/sha3/KeccakHashtimes4.c" "$src/lib/sha3/KeccakSpongetimes4.c" \
      "$src/lib/sha3/opt64/KeccakP-1600-opt64.c" \
      "$src/lib/sha3/opt64/KeccakP-1600-times4-on1.c" \
      -L"$ssl/lib" -lcrypto -lm -o "$work/sdith/gen_$v"
    "$work/sdith/gen_$v" "$out/sdith_$v.bin" "$msg_bytes"
  done
}

# SQIsign (round-3 package, p324_3). The reference builds with CMake
# (3.13 or later), out of tree under $work/sqisign/ref with link-time
# optimization, so the harness is compiled to an object first and linked
# with -flto against the package's static libraries. Three fixtures: the
# messages 00 01 .., 07 08 .. and 5b 5c .., each under a fresh key.
build_sqisign() {
  local src="$refs/src/sqisign/SQIsign/Reference_Implementation"
  local dir="$work/sqisign" lib v=p324_3 m libs=""
  mkdir -p "$dir"
  cmake -S "$src" -B "$dir/ref" -DSQISIGN_BUILD_TYPE=ref \
    -DCMAKE_BUILD_TYPE=Release >"$dir/cmake.log" 2>&1
  cmake --build "$dir/ref" --target "sqisign_${v}_nistapi" -j4 \
    >"$dir/build.log" 2>&1
  lib="$dir/ref/src"
  for m in signature verification id2iso quaternion hd ec gf mp precomp; do
    libs="$libs $lib/$m/ref/$v/libsqisign_${m}_$v.a"
  done
  "$cc" -O2 -std=c11 -w -DSQISIGN_VARIANT="$v" -DSQISIGN_BUILD_TYPE_REF \
    -DENABLE_SIGN -I"$src/src/nistapi/$v" -I"$src/include" \
    -c "$here/gen_fixture.c" -o "$dir/gen_fixture_$v.o"
  # shellcheck disable=SC2086
  "$cc" -O2 -flto "$dir/gen_fixture_$v.o" "$lib/libsqisign_${v}_nistapi.a" \
    "$lib/libsqisign_$v.a" $libs \
    "$lib/common/generic/libsqisign_common_sys.a" -lm -o "$dir/gen_$v"
  "$dir/gen_$v" "$out/sqisign_$v.bin" "$msg_bytes"
  "$dir/gen_$v" "$out/sqisign_${v}_b.bin" "$msg_bytes" 7
  "$dir/gen_$v" "$out/sqisign_${v}_c.bin" "$msg_bytes" 91
}

for s in $schemes; do
  case "$s" in
    uov) build_uov ;;
    mayo) build_mayo ;;
    snova) build_snova ;;
    qruov) build_qruov ;;
    hqc) build_hqc ;;
    mqom) build_mqom ;;
    faest) build_faest ;;
    sdith) build_sdith ;;
    sqisign) build_sqisign ;;
    *) echo "make_fixtures.sh: no recipe for $s" >&2; exit 2 ;;
  esac
done
