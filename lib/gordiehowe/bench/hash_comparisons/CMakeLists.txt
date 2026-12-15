# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# The hash comparison harnesses: SHA-256 and Keccak proved alone, the
# batched mode against GKR and, for SHA-256, against Longfellow's own
# pipeline.

# The SHAKE256 work of the H domains alone, batched against in-GKR Keccak.
gordiehowe_add_test(keccak_compare_test SETS gf128_sha256 gf256)
target_link_libraries(keccak_compare_test ml_dsa sha3)
# SHA-256 alone: Longfellow's own pipeline, its flat circuit inside
# GordieHowe, and the batched gadget.
gordiehowe_add_test(sha256_compare_test SETS gf128_sha256 gf256)
target_link_libraries(sha256_compare_test flatsha)

# The bench executables (bench/cli.h), in the build tree's bench/.
gordiehowe_add_bench(keccak_compare_bench SETS gf128_sha256 gf256)
target_link_libraries(keccak_compare_bench ml_dsa sha3)
gordiehowe_add_bench(sha256_compare_bench SETS gf128_sha256 gf256)
target_link_libraries(sha256_compare_bench flatsha)

# The aggregation study uses the application's full parameter set, including
# the system-level seal, and lets the planner choose the tableau.
gordiehowe_add_bench(aggregation_hash_bench SETS gf128_sha256 gf256)
target_link_libraries(aggregation_hash_bench flatsha)
gordiehowe_add_bench(aggregation_kernel_bench SETS gf128_sha256 gf256)
target_link_libraries(aggregation_kernel_bench ml_dsa sha3)
gordiehowe_add_test(aggregation_projection_test SETS gf128_sha256 gf256)
gordiehowe_add_bench(aggregation_signed_bench SETS rom_emu qrom_emu)
target_link_libraries(aggregation_signed_bench flatsha ml_dsa sha3 OpenSSL::Crypto)
gordiehowe_add_bench(aggregation_issued_bench SETS rom_emu gf128_sha256)
target_link_libraries(aggregation_issued_bench flatsha ml_dsa sha3 OpenSSL::Crypto)
add_test(NAME GordieHoweIssuedBlock.BindsSignedWallets
         COMMAND aggregation_issued_bench bench --profile v2 --lanes 2 --depth 4
                                        --reps 1 --check-binding)
add_test(NAME GordieHoweIssuedBlock.QuadraticSignedWalletPaths
         COMMAND aggregation_issued_bench bench --profile v2 --lanes 2 --depth 2
                                        --reps 1 --seed 41 --quadratic --check-binding)
foreach(profile IN ITEMS narrow v2)
  add_test(NAME GordieHoweIssuedBlock.Interpolation.${profile}
           COMMAND aggregation_issued_bench rs --profile ${profile} --lanes 2 --seed 41 --reps 1)
endforeach()
add_test(NAME GordieHoweIssuedBlock.CommittedInterpolation
         COMMAND aggregation_issued_bench rs --profile v2 --lanes 2 --seed 41 --reps 1
                                         --prove-endpoints --terminal-cells 4096)
add_test(NAME GordieHoweIssuedBlock.PacketLayout
         COMMAND aggregation_issued_bench layout --profile v2 --lanes 2 --seed 41 --path-depth 2)
add_test(NAME GordieHoweIssuedBlock.PacketFields
         COMMAND aggregation_issued_bench layout --profile v2 --lanes 1 --seed 41 --prove --batch-seeds --check-binding)
add_test(NAME GordieHoweIssuedBlock.PacketBatchPrefix
         COMMAND aggregation_issued_bench layout --profile v2 --lanes 1 --seed 41 --prove --batch-prefix response --check-binding)
add_test(NAME GordieHoweIssuedBlock.BinaryLeaf
         COMMAND aggregation_issued_bench layout --profile v2 --lanes 1 --seed 41 --prove --h-leaves 1 --path-depth 2 --check-binding)
add_test(NAME GordieHoweIssuedBlock.AuthenticatedOpenings
         COMMAND aggregation_issued_bench layout --profile v2 --lanes 1 --seed 41 --prove --public-trees --check-binding)
add_test(NAME GordieHoweIssuedBlock.StandalonePrivateLeaves
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --h-leaves 1 --seed 41 --check-binding)
add_test(NAME GordieHoweIssuedBlock.StandaloneAffineLeaves
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --h-leaves 1 --seed 41 --leaf-only --check-binding)
add_test(NAME GordieHoweIssuedBlock.StandaloneRadiusQueries
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --h-leaves 1 --seed 41 --leaf-only --rate-denominator 4 --check-binding)
add_test(NAME GordieHoweIssuedBlock.StandaloneShortTerminal
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --h-leaves 1 --seed 41 --leaf-only --rate-denominator 8 --omit-terminal-coordinate --check-binding)
add_test(NAME GordieHoweIssuedBlock.PackedRounds
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --seed 41
                 --packed-rounds --check-binding)
add_test(NAME GordieHoweIssuedBlock.PackedWallet
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --seed 41
                 --packed-wallet --check-binding)
add_test(NAME GordieHoweIssuedBlock.PackedH
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --seed 41
                 --packed-h --check-binding)
add_test(NAME GordieHoweIssuedBlock.PackedOpening
         COMMAND aggregation_issued_bench packed-opening --profile v2 --lanes 1 --seed 41)
add_test(NAME GordieHoweIssuedBlock.NativeH
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 3 --seed 41
                 --native-h --batch-wallets 2 --check-binding)
add_test(NAME GordieHoweIssuedBlock.CompactSwitch
         COMMAND aggregation_issued_bench private-leaves --profile v2 --lanes 1 --h-leaves 1
                 --leaf-only --compact-switch --check-binding)
add_test(NAME GordieHoweIssuedBlock.CompactInterpolation
         COMMAND aggregation_issued_bench rs --profile v2 --lanes 2 --seed 41 --reps 1
                 --prove-endpoints --terminal-cells 4096 --compact-switch)
add_test(NAME GordieHoweIssuedBlock.ArchivedWallet
         COMMAND python3 ${CMAKE_CURRENT_SOURCE_DIR}/../../../../analysis/aggregation/check_issued_file_input.py
                 $<TARGET_FILE:aggregation_issued_bench>
                 ${CMAKE_CURRENT_SOURCE_DIR}/../../../../analysis/fixtures/signed-v2-seed41)
add_test(NAME GordieHoweIssuedBlock.PublicPadding
         COMMAND aggregation_issued_bench padding --profile v2 --lanes 1 --seed 41 --reps 1)
set_tests_properties(GordieHoweIssuedBlock.BindsSignedWallets
                     GordieHoweIssuedBlock.QuadraticSignedWalletPaths
                     GordieHoweIssuedBlock.Interpolation.narrow
                     GordieHoweIssuedBlock.Interpolation.v2
                     GordieHoweIssuedBlock.PacketLayout
                     GordieHoweIssuedBlock.PacketFields
                     GordieHoweIssuedBlock.PacketBatchPrefix
                     GordieHoweIssuedBlock.BinaryLeaf
                     GordieHoweIssuedBlock.AuthenticatedOpenings
                     GordieHoweIssuedBlock.StandalonePrivateLeaves
                     GordieHoweIssuedBlock.StandaloneAffineLeaves
                     GordieHoweIssuedBlock.StandaloneRadiusQueries
                     GordieHoweIssuedBlock.StandaloneShortTerminal
                     GordieHoweIssuedBlock.PackedWallet
                     GordieHoweIssuedBlock.PackedRounds
                     GordieHoweIssuedBlock.PackedH
                     GordieHoweIssuedBlock.PackedOpening
                     GordieHoweIssuedBlock.NativeH
                     GordieHoweIssuedBlock.CompactSwitch
                     GordieHoweIssuedBlock.CompactInterpolation
                     GordieHoweIssuedBlock.ArchivedWallet
                     GordieHoweIssuedBlock.PublicPadding
                     GordieHoweIssuedBlock.CommittedInterpolation PROPERTIES
                     ENVIRONMENT "GH_THREADS=single;GH_ROUND_TARGET=246")
