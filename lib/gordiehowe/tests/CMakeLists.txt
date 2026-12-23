# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# The tests of the GordieHowe core: the compiler, the proof system and the
# library functions (gordiehowe_add_test, ../CMakeLists.txt).
gordiehowe_add_test(gordiehowe_test gordiehowe_structure_test.cc
                    gordiehowe_packing_test.cc gordiehowe_expr_test.cc
                    gordiehowe_expr_ops_test.cc gordiehowe_relation_test.cc
                    gordiehowe_runtime_file_test.cc
                    gordiehowe_batch_form_test.cc
                    gordiehowe_coord_sumcheck_test.cc
                    SETS gold4_gf128_sha256 gold4_gf128 gf128 gf256)
# Batched relations and the Keccak instance.
gordiehowe_add_test(gordiehowe_batch_test gordiehowe_batch_mac_test.cc
                    gordiehowe_batch_shake_test.cc
                    gordiehowe_batch_words_test.cc
                    gordiehowe_batch_merge_test.cc
                    gordiehowe_live_rows_test.cc
                    SETS gf128_sha256 gold4 gf128_3 qrom_emu gf256)
target_link_libraries(gordiehowe_batch_test sha3)
gordiehowe_add_test(gordiehowe_folding_test gordiehowe_issued_trace_test.cc
                    gordiehowe_merkle_cut_test.cc
                    gordiehowe_recursive_switch_test.cc
                    gordiehowe_packed_bit_opening_test.cc
                    gordiehowe_packed_wallet_test.cc
                    gordiehowe_aggregate_native_trace_test.cc
                    gordiehowe_signed_wallet_layout_test.cc
                    gordiehowe_signed_wallet_h_circuit_test.cc
                    gordiehowe_quadratic_aggregate_test.cc
                    SETS gf128_sha256 gf256 rom_emu)
target_link_libraries(gordiehowe_folding_test flatsha ml_dsa sha3 OpenSSL::Crypto)
target_compile_definitions(gordiehowe_folding_test PRIVATE
  "GH_SIGNED_V2_FIXTURE=\"${CMAKE_SOURCE_DIR}/../analysis/fixtures/signed-v2-seed41.proof\"")
# The lowerings (ranges, selection, equalities).
gordiehowe_add_test(gordiehowe_lowering_test
                    gordiehowe_lowering_select_test.cc SETS gold4_gf256)
# Branch-free witness helpers against test-only reference implementations.
gordiehowe_add_test(gordiehowe_ct_test)
# The power bases of the binary subfields of GF(2^128) and GF(2^256): every
# proper degree's generator has that degree, and d = 16's basis is F.beta.
gordiehowe_add_test(gordiehowe_subfield_test)
# wide_int.h's fixed-width integers (bounds, intervals, certificates) and
# ct.h's operations on them.
gordiehowe_add_test(wide_int_test)
# mac_tail.h: the arithmetic of the MAC's tail by modular masking.
gordiehowe_add_test(gordiehowe_mac_tail_test)
# The selector-free claim of the masked zerocheck's rounds against the
# prefixed claim (compiler/field_skip.h), at the roots of the eq factors.
gordiehowe_add_test(gordiehowe_selector_free_test)
# A merged batch under the linear terminal (compiler/field_skip.h) at the
# V2 parameter sets, beside the published format.
gordiehowe_add_test(gordiehowe_merged_terminal_test
                    SETS gf128_sha256 rom_emu gf256 qrom_emu)
target_link_libraries(gordiehowe_merged_terminal_test ml_dsa sha3)
# The transcript forks and joins (transcript_fork.h).
gordiehowe_add_test(gordiehowe_transcript_fork_test)
# The task pool's nesting and its waiting callers' help (threads.h).
gordiehowe_add_test(gordiehowe_threads_test)
# Operators (native NTT plans, NTT forms, spectral circuits).
gordiehowe_add_test(gordiehowe_operators_test
                    gordiehowe_operators_systems_test.cc
                    gordiehowe_operators_rings_test.cc SETS gold4)
# The MACConv tests over F_p256.
target_link_libraries(gordiehowe_operators_test ec)
# One Keccak batch shared by several sponge calls.
gordiehowe_add_test(gordiehowe_keccak_test SETS gf128_sha256 gf128 gf256)
target_link_libraries(gordiehowe_keccak_test sha3 xkcp)
# SHA-2 (sha2.h, sha256.h): the host side, the family's functions, and
# SHA-256 proofs in both modes (the GKR mode runs Longfellow's flat SHA-256
# circuit and witness, flatsha).
gordiehowe_add_test(gordiehowe_sha256_test gordiehowe_sha256_system_test.cc
                    gordiehowe_sha2_test.cc SETS gf128_sha256 gf256)
target_link_libraries(gordiehowe_sha256_test flatsha)
# Batched forms of sums of products and of many operands, and the degree
# cuts (compiler/batch_form.h, bit_skip.h, degree_cuts.h).
gordiehowe_add_test(gordiehowe_batch_cuts_test SETS gf128_sha256 gf256)
target_link_libraries(gordiehowe_batch_cuts_test flatsha)
# D.commit: committed values equal to expressions, their witnesses
# evaluated by the compiler.
gordiehowe_add_test(gordiehowe_commit_test SETS gf128_sha256 gf256 gold4)
target_link_libraries(gordiehowe_commit_test sha3)
# The protocol hash of each field profile: digest and salt sizes, and a
# proof under one hash rejected under the other.
gordiehowe_add_test(gordiehowe_profile_hash_test SETS gf128_sha256 gf128 gf256)
# A serialized proof's bytes by component (proof_bytes.h).
gordiehowe_add_test(gordiehowe_proof_bytes_test SETS rom_emu)
# The opened columns' coding at each parameter set (zk/zk_proof.h's
# ColumnCoding): the writer's encoding only at the V2 parameters.
gordiehowe_add_test(gordiehowe_column_coding_test SETS rom_emu qrom_emu)
target_link_libraries(gordiehowe_column_coding_test ml_dsa sha3)
# Small systems at the V2 stage A format, exported for a first reader of the
# plan's V2 records (compiler/v2_export.h).
gordiehowe_add_test(gordiehowe_v2_small_export_test
                    SETS gf128_sha256 rom_emu gf256 qrom_emu)
target_link_libraries(gordiehowe_v2_small_export_test ml_dsa sha3)
# A batch of degree 4 under the linear terminal, exported as formal's
# fixture of the degree-D terminal (Test.Quartic.V2Params).
gordiehowe_add_test(gordiehowe_degree_d_export_test
                    SETS gf128_sha256 rom_emu)
target_link_libraries(gordiehowe_degree_d_export_test ml_dsa sha3)
# The smallest relation over GF(2^256), exported as formal's fixtures of the
# exported packing edges (Test.BitNot, Test.BitNotTower, Test.BitNotChain2/4/8,
# Test.BitNotByte and Test.BitNotNibble at QROMParams).
gordiehowe_add_test(gordiehowe_bit_not_export_test
                    SETS gf256 qrom_emu)
target_link_libraries(gordiehowe_bit_not_export_test ml_dsa sha3)
# The seal (CompileProfile::seal) on systems of one, two and three domains
# at the V2 parameters beside their published siblings.
gordiehowe_add_test(gordiehowe_seal_test
                    SETS gf128_sha256 gf256 rom_emu qrom_emu rom_composite
                    qrom_composite)
target_link_libraries(gordiehowe_seal_test ml_dsa sha3)
# A compiled system's proof layout and a verification's trace on the
# proof-format systems (proof_layout.h, verifier_trace.h).
gordiehowe_add_test(gordiehowe_proof_layout_test
                    SETS gf128_sha256 gf256 rom_emu qrom_emu rom_composite
                    qrom_composite)
target_link_libraries(gordiehowe_proof_layout_test ml_dsa sha3)
# The V2 parameters beside their published siblings on the ECDSA mDL, the
# ML-DSA-44 proofs of possession and the Falcon-512 emulated one.
gordiehowe_add_test(gordiehowe_v2_profile_test
                    EXAMPLES mldsa_emulated mldsa_native falcon_emulated
                    SETS mdoc rom_emu rom_ml_dsa qrom_emu qrom_ml_dsa)
target_link_libraries(gordiehowe_v2_profile_test ml_dsa sha3 flatsha util
                      OpenSSL::Crypto)
# The V2 parameters' front end (the single-hand GKR) on the same systems
# and on small ones.
gordiehowe_add_test(gordiehowe_v2_front_end_test
                    EXAMPLES mldsa_emulated mldsa_native falcon_emulated
                    SETS mdoc rom_emu rom_ml_dsa qrom_emu qrom_ml_dsa
                    gf128_sha256 gf256)
target_link_libraries(gordiehowe_v2_front_end_test ml_dsa sha3 flatsha util
                      OpenSSL::Crypto)
# The MAC's tail by modular masking (CompileProfile::mac_modular_tail) on
# systems of two domains.
gordiehowe_add_test(gordiehowe_mac_modular_test
                    SETS rom_emu qrom_emu rom_falcon_native
                    qrom_falcon_native)
target_link_libraries(gordiehowe_mac_modular_test ml_dsa sha3)
# The MAC equality's odd side is Boolean: a prover whose side is no bit
# vector is rejected by the odd domain's Boolean checks under both tails,
# and the MAC refuses a side without a Boolean constraint.
gordiehowe_add_test(gordiehowe_mac_boolean_test SETS rom_emu qrom_emu)
target_link_libraries(gordiehowe_mac_boolean_test ml_dsa sha3)
# The round target (compiler/round_target.h): the challenges' second draws,
# independent MAC keys, skip widths and coordinate points, on a system of
# two domains at the V2 parameters.
gordiehowe_add_test(gordiehowe_round_target_test SETS rom_emu qrom_emu)
target_link_libraries(gordiehowe_round_target_test ml_dsa sha3)
# The link in the exponent in its exact case (link.h), between the lattice
# statements' fields: Goldilocks^2 and F_q^6 against GF(2^128), Goldilocks^4
# and F_q^11 against GF(2^256), on a system of two domains at the V2
# parameters.
gordiehowe_add_test(gordiehowe_link_test
                    SETS rom_emu qrom_emu rom_ml_dsa qrom_ml_dsa)
target_link_libraries(gordiehowe_link_test ml_dsa sha3)
# The native norm and encodability gadgets, gadget certificates.
gordiehowe_add_test(gordiehowe_norm_test SETS fp14_9 falcon20)
# assert_mod, the MAC lowering and the range groups.
gordiehowe_add_test(gordiehowe_mod_test SETS mod)
# The per-chunk MAC ablation (CompileProfile::unsound_per_chunk_mac).
gordiehowe_add_test(gordiehowe_per_chunk_mac_test SETS rom_emu qrom_emu)
# Interval propagation through products, assert_int_equal and the conv
# realizations.
gordiehowe_add_test(gordiehowe_int_equal_test SETS mod)
# The export of a GKR circuit's expression emission (compiler/emit_export.h).
gordiehowe_add_test(gordiehowe_emit_export_test SETS mod)
# The GHC writer and reader (compiler/ghc.h, ghc_gkr.h), and the GKR
# schema's text against the Lean types' (formal/scripts/ghc_schema.txt).
gordiehowe_add_test(gordiehowe_ghc_test)
set_source_files_properties(gordiehowe_ghc_test.cc PROPERTIES COMPILE_DEFINITIONS
  "GH_GHC_SCHEMA_FILE=\"${CMAKE_SOURCE_DIR}/../formal/scripts/ghc_schema.txt\"")
# The Ligero parameter choice (compiler/ligero_choice.h).
gordiehowe_add_test(gordiehowe_ligero_choice_test)
# The compiled plan as Lean data (plan_export.h).
gordiehowe_add_test(gordiehowe_plan_export_test SETS gold4_gf256 gf128_sha256)
# Public tables, ordered selection and record permutations.
gordiehowe_add_test(gordiehowe_table_test SETS gold4_gf256)
# F_p256: a prime, unpacked domain, and its per-cell, per-term and
# per-instance rates.
gordiehowe_add_test(gordiehowe_p256_test SETS p256)
gordiehowe_add_test(gordiehowe_sample_test SETS gf128 gf128_sha256)
target_link_libraries(gordiehowe_sample_test ml_dsa sha3)
# The library functions over the core (windows, ordered selection, memory
# checking, multiset equality, word arithmetic) in a binary and an odd
# field.
gordiehowe_add_test(gordiehowe_library_test SETS gf128 gold4)
# The example program listings of gordiehowe_spec_examples_test.cc as tests.
gordiehowe_add_test(gordiehowe_spec_examples_test)
target_link_libraries(gordiehowe_spec_examples_test ml_dsa sha3)

# Compiler tests on the example applications' systems (EXAMPLES links
# their builders, examples/CMakeLists.txt).
# The constructions' batches over their live rows against all their rows,
# single- and multi-threaded, byte for byte (field_skip.h; live_rows_test.cc).
gordiehowe_add_test(live_rows_test live_rows_falcon_native_test.cc
                    live_rows_mldsa_native_test.cc
                    live_rows_mldsa_emulated_test.cc
                    EXAMPLES falcon_emulated falcon_native mldsa_native mldsa_emulated
                    SETS rom_emu qrom_emu rom_ml_dsa qrom_ml_dsa
                    rom_falcon_native qrom_falcon_native)
target_link_libraries(live_rows_test ml_dsa sha3 OpenSSL::Crypto)
# The placement rule (placement.h) on small domains of the profiles' fields,
# and the microbench of its rates (DISABLED_Rates).
gordiehowe_add_test(placement_test
                    SETS rom_ml_dsa qrom_ml_dsa rom_falcon_native
                    qrom_falcon_native rom_emu qrom_emu p256 rom_fp128)
target_link_libraries(placement_test ml_dsa sha3)
# The tree-cost experiment: forced chains and the per-stage microbench.
gordiehowe_add_test(tree_cost_test
                    SETS rom_ml_dsa qrom_ml_dsa rom_falcon_native
                    qrom_falcon_native rom_emu qrom_emu)
target_link_libraries(tree_cost_test ml_dsa sha3)
# The low-degree test's repetitions end to end.
gordiehowe_add_test(ldt_reps_test
                    SETS rom_ml_dsa qrom_ml_dsa rom_falcon_native
                    qrom_falcon_native)
target_link_libraries(ldt_reps_test ml_dsa sha3)
# assert_in (membership.h) in both profiles' ML-DSA native fields and in
# F_p256: fixed kappa and gamma packing, several tables per domain, and
# assert_range as assert_in on [0, n).
gordiehowe_add_test(membership_test SETS rom_ml_dsa qrom_ml_dsa p256)
target_link_libraries(membership_test ml_dsa sha3)
# Interval propagation in prime fields above 2^127: Fp128 (the RSA system's
# A profile) and F_p256, values unrequested, requested at p and at 2^100,
# and assert_int_equal's no-wrap check over them.
gordiehowe_add_test(wide_prime_interval_test SETS rom_fp128 p256)
target_link_libraries(wide_prime_interval_test flatsha util OpenSSL::Crypto)
# The compile time of four relations,
# the provisional pass's tableau against the scheduled circuit's, and the
# lazy provisional tableau against the one computed up front.
gordiehowe_add_test(compile_time_test
                    EXAMPLES falcon_native falcon_emulated mldsa_native composite
                    SETS rom_falcon_native qrom_falcon_native
                    rom_ml_dsa qrom_ml_dsa rom_emu qrom_emu
                    rom_composite qrom_composite mdoc qrom_ecdsa)
target_link_libraries(compile_time_test ml_dsa sha3 flatsha util
                      OpenSSL::Crypto)
# The per-chunk MAC ablation's untimed smoke check on the ECDSA mDL, the
# emulated ML-DSA-44 proof of possession and the post-quantum mDL's arms
# at the ROM parameters (DISABLED_ tests: run them explicitly).
gordiehowe_add_test(per_chunk_mac_test
                    EXAMPLES mldsa_emulated
                    SETS mdoc rom_emu rom_ml_dsa)
target_link_libraries(per_chunk_mac_test ml_dsa sha3 flatsha util
                      OpenSSL::Crypto)
