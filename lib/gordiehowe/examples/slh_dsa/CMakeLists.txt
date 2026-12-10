# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

gordiehowe_add_test(slh_dsa_test SETS gf128_sha256)
target_link_libraries(slh_dsa_test OpenSSL::Crypto)
gordiehowe_add_bench(slh_dsa_bench SETS gf128_sha256 gf256)
target_link_libraries(slh_dsa_bench OpenSSL::Crypto)

gordiehowe_add_bench(slh_shake_path_bench SETS gf128_sha256)
target_link_libraries(slh_shake_path_bench OpenSSL::Crypto)

foreach(path_kind IN ITEMS wots xmss)
  add_test(NAME SlhDsa.PathFold.${path_kind}
           COMMAND slh_shake_path_bench ${path_kind} 2 1 --check)
  set_tests_properties(SlhDsa.PathFold.${path_kind} PROPERTIES
                       ENVIRONMENT "GH_THREADS=single;GH_ROUND_TARGET=246")
endforeach()
