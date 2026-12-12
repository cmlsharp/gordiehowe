# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# The example applications, one directory each: the relation headers, their
# host and testing headers, their tests and their bench executable.
#   mldsa/             ML-DSA-44/65/87 proofs of possession (native and
#                      emulated)
#   falcon/            Falcon-512 and Falcon-1024 proofs of possession (native
#                      and emulated)
#   rings/             ML-DSA-44/65/87, Falcon-512 and Falcon-1024 private rings
#   rsa/               RSA-2048 PKCS#1 v1.5 proof of possession
#   p256/              P-256 gadgets (ECDSA verification, scalar mult)
#   mdoc/              the ECDSA mDL (v7 mdoc)
#   pq_mdoc/           the post-quantum mDL
#   composite/         the ML-DSA-44 + ECDSA P-256 composite signature
#   sha256/            SHA-256 preimage (bench/hash_comparisons/ runs it)
#   keccak/            SHA3-256 preimage (bench/hash_comparisons/ runs it)
#   sigpop/            proofs of possession of the NIST additional-signature
#                      candidates (docs/signature-pop.md): the shared parts
#                      and the master bench; uov/, mayo/, snova/, qruov/,
#                      faest/, mqom/, sdith/ and sqisign/ are its schemes,
#                      and hqc/ the HQC-KEM proof of plaintext knowledge
#   shared/            setup and test helpers the applications share
#
# The example systems' builders are explicitly instantiated for every
# field profile (instances.h's GORDIEHOWE_EXAMPLE_PROFILES): one static
# library per system, gordiehowe_example_<system>, of one translation unit
# per profile (<app>/instantiations/<system>_<suffix>.cc for each suffix
# below), so they compile once and in parallel, and a test or bench lists
# the systems it uses after EXAMPLES. Every other unit that includes
# instances.h sees the builders as extern templates and compiles none. A
# new profile is a suffix here and a unit per system.
set(GORDIEHOWE_EXAMPLE_PROFILE_SUFFIXES rom qrom v2 v2q)
macro(gordiehowe_add_example_system SYS)
  set(GH_EXAMPLE_UNITS "")
  foreach(SUFFIX ${GORDIEHOWE_EXAMPLE_PROFILE_SUFFIXES})
    list(APPEND GH_EXAMPLE_UNITS
         ${CMAKE_CURRENT_SOURCE_DIR}/instantiations/${SYS}_${SUFFIX}.cc)
  endforeach()
  add_library(gordiehowe_example_${SYS} STATIC ${GH_EXAMPLE_UNITS})
  gordiehowe_use_pch(gordiehowe_example_${SYS})
endmacro()

add_subdirectory(mldsa)
add_subdirectory(falcon)
add_subdirectory(rings)
add_subdirectory(p256)
add_subdirectory(mdoc)
add_subdirectory(pq_mdoc)
add_subdirectory(rsa)
add_subdirectory(composite)
add_subdirectory(sigpop)
add_subdirectory(sqisign)
