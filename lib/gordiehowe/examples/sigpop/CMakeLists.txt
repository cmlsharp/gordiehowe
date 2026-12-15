# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# The proofs of possession of the NIST additional-signature candidates
# (docs/signature-pop.md): one translation unit per scheme family
# (<family>/<family>_schemes.cc) and the master bench, sigpop_bench. The
# tests prove and verify possession of the checked-in reference fixtures
# (analysis/signature-pop/fixtures) for both relations and run the negative
# cases.
gordiehowe_add_bench(sigpop_bench ../uov/uov_schemes.cc
                     ../mayo/mayo_schemes.cc
                     ../snova/snova_schemes.cc
                     ../qruov/qruov_schemes.cc
                     ../hqc/hqc_schemes.cc
                     ../mqom/mqom_schemes.cc
                     ../faest/faest_schemes.cc
                     ../sdith/sdith_schemes.cc
                     ../sqisign/sqisign_schemes.cc
                     SETS gf128_sha256 gf256 rom_emu qrom_emu rom_sqi qrom_sqi)
target_link_libraries(sigpop_bench OpenSSL::Crypto)
set(GH_SIGPOP_FIXTURES ${CMAKE_SOURCE_DIR}/../analysis/signature-pop/fixtures)
foreach(SET uov-Ip-pkc uov-Is-pkc mayo-1 mayo-2 snova-I-B snova-I-K
            snova-I-S qruov-1-l3-aes qruov-1-l3-aes-rej hqc-1 sqisign-1)
  foreach(PROFILE v2 v2q)
    add_test(NAME SigPop.${SET}.${PROFILE}
             COMMAND sigpop_bench bench --fixtures ${GH_SIGPOP_FIXTURES}
                     --schemes ${SET} --profile ${PROFILE} --reps 1 --check)
    set_tests_properties(SigPop.${SET}.${PROFILE} PROPERTIES
                         ENVIRONMENT "GH_THREADS=single")
  endforeach()
endforeach()

# Measurements of the FAEST proof of possession's gadgets on their own
# (../faest/faest_lab.cc).
add_executable(faest_lab ../faest/faest_lab.cc)
target_link_libraries(faest_lab ec algebra util pthread OpenSSL::Crypto
                      gordiehowe_instances_gf128_sha256
                      gordiehowe_instances_gf256)
gordiehowe_use_pch(faest_lab)
set_target_properties(faest_lab PROPERTIES RUNTIME_OUTPUT_DIRECTORY
                      ${CMAKE_BINARY_DIR}/bench)

gordiehowe_add_test(aes_lanes_test SETS gf128_sha256 gf256)
target_link_libraries(aes_lanes_test OpenSSL::Crypto)

gordiehowe_add_test(packed_map_test SETS gf128_sha256 gf256 rom_emu qrom_emu)
target_link_libraries(packed_map_test OpenSSL::Crypto)
