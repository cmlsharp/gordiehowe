# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# Domain H of v7 mdoc (mdoc_hash.h) on Longfellow's test vectors, through
# Longfellow's witness parser.
gordiehowe_add_test(mdoc_hash_test SETS gf128_sha256)
target_link_libraries(mdoc_hash_test flatsha)
# Domain A of plain mdoc, F_p256: ECDSA P-256 by fixed- and variable-base
# chains (p256_ecdsa.h, mdoc_signatures.h).
gordiehowe_add_test(mdoc_signatures_test SETS p256)
target_link_libraries(mdoc_signatures_test flatsha util OpenSSL::Crypto)
# Plain mdoc in one proof (mdoc.h): domain H = GF(2^128) hashes, domain
# A = F_p256 verifies the signatures, and the MAC equality of e, dpkx and
# dpky joins them.
gordiehowe_add_test(mdoc_test SETS mdoc)
target_link_libraries(mdoc_test flatsha util OpenSSL::Crypto)
# The link in the exponent in its rescaled case, between GF(2^128) and
# F_p256 (link.h): a system of two domains, and the mDL.
gordiehowe_add_test(mdoc_link_test SETS mdoc)
target_link_libraries(mdoc_link_test flatsha util OpenSSL::Crypto)
# The context's checks (the document type and the namespace, mdoc_hash.h's
# MdocContext): in domain H alone, on the vectors and on MSOs of two
# namespaces, and in the V2 parameters' presentation relation.
gordiehowe_add_test(mdoc_context_test SETS gf128_sha256)
target_link_libraries(mdoc_context_test flatsha)
gordiehowe_add_test(mdoc_namespace_test SETS gf128_sha256)
target_link_libraries(mdoc_namespace_test flatsha)
gordiehowe_add_test(mdoc_presentation_test SETS mdoc)
target_link_libraries(mdoc_presentation_test flatsha util OpenSSL::Crypto)

# The bench executable (bench/cli.h), in the build tree's bench/, and the
# measurement bench of plain mdoc's domain H alone.
gordiehowe_add_bench(mdoc_bench SETS mdoc)
target_link_libraries(mdoc_bench flatsha util OpenSSL::Crypto)
gordiehowe_add_bench(mdoc_hash_bench SETS gf128_sha256)
target_link_libraries(mdoc_hash_bench flatsha)
