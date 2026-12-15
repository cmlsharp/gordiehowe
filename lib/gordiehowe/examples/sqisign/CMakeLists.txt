# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# SQIsign (p = 3 2^324 - 1). The proof of possession (sqisign.h's Pop) is a
# scheme of sigpop_bench (sqisign_schemes.cc, built there). sqisign_bench
# measures the emulated F_p arithmetic and the relation's parts, and checks
# the host verifier and the tapes without a proof.
gordiehowe_add_bench(sqisign_bench SETS gf128_sha256 gf256 rom_emu qrom_emu)
target_link_libraries(sqisign_bench OpenSSL::Crypto)

# The host verifier and every part's tape on the checked-in fixture, and
# the proof of the part that ends at the challenge curve with its negative
# cases. The full native proof runs under SigPop.sqisign-1.
gordiehowe_add_test(sqisign_native_test SETS rom_sqi)
target_link_libraries(sqisign_native_test OpenSSL::Crypto)
set(GH_SQISIGN_FIXTURE
    ${CMAKE_SOURCE_DIR}/../analysis/signature-pop/fixtures/sqisign_p324_3.bin)
add_test(NAME Sqisign.host
         COMMAND sqisign_bench host --fixture ${GH_SQISIGN_FIXTURE})
add_test(NAME Sqisign.challenge.v2
         COMMAND sqisign_bench prove --part challenge --fixture
                 ${GH_SQISIGN_FIXTURE} --profile v2 --reps 1 --check)
set_tests_properties(Sqisign.challenge.v2 PROPERTIES
                     ENVIRONMENT "GH_THREADS=single")
add_test(NAME Sqisign.mul.v2q
         COMMAND sqisign_bench mul --profile v2q --mults 256 --reps 1)
set_tests_properties(Sqisign.mul.v2q PROPERTIES ENVIRONMENT "GH_THREADS=single")
