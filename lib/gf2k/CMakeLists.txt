# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
proofs_add_tests(gf2_128_karatsuba_test)
# Longfellow's own tests, unchanged (third_party/longfellow/lib/gf2k).
longfellow_add_tests(gf2_128_test lch14_reed_solomon_test lch14_test)
