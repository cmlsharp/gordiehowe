# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# The SLH-DSA-SHA2-128s and SLH-DSA-SHAKE-128s proofs of possession
# (slh_dsa.h), whose example signatures OpenSSL makes.
gordiehowe_add_test(slh_dsa_test SETS gf128_sha256)
target_link_libraries(slh_dsa_test OpenSSL::Crypto)

# The bench executable (bench/cli.h), in the build tree's bench/.
gordiehowe_add_bench(slh_dsa_bench SETS gf128_sha256 gf256)
target_link_libraries(slh_dsa_bench OpenSSL::Crypto)
