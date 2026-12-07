# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

gordiehowe_add_test(slh_dsa_test SETS gf128_sha256)
target_link_libraries(slh_dsa_test OpenSSL::Crypto)
gordiehowe_add_bench(slh_dsa_bench SETS gf128_sha256 gf256)
target_link_libraries(slh_dsa_bench OpenSSL::Crypto)
