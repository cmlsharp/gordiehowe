# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

# Falcon proofs of possession of both parameter sets (falcon_params.h):
# the native arm (falcon_native.h) and the emulated arm (falcon_emulated.h),
# over the hash domain of falcon_hash.h. One example system per (set, arm),
# one translation unit per profile (instantiations/).
gordiehowe_add_example_system(falcon_native)
gordiehowe_add_example_system(falcon_emulated)
gordiehowe_add_example_system(falcon1024_native)
gordiehowe_add_example_system(falcon1024_emulated)

gordiehowe_add_test(falcon_emulated_test falcon_emulated_layout_test.cc
                    falcon_emulated_threads_test.cc
                    EXAMPLES falcon_emulated
                    SETS rom_emu qrom_emu)
target_link_libraries(falcon_emulated_test sha3)
# The export of Falcon-512 emulated at the V2 stage A format
# (examples/shared/v2_stage_profiles.h; compiler/v2_export.h).
gordiehowe_add_test(falcon_v2_stage_export_test
                    EXAMPLES falcon_emulated
                    SETS rom_emu qrom_emu)
target_link_libraries(falcon_v2_stage_export_test sha3)
gordiehowe_add_test(falcon_native_test
                    EXAMPLES falcon_native
                    SETS rom_falcon_native qrom_falcon_native)
target_link_libraries(falcon_native_test sha3)
gordiehowe_add_test(falcon1024_emulated_test
                    EXAMPLES falcon1024_emulated
                    SETS rom_emu qrom_emu)
target_link_libraries(falcon1024_emulated_test sha3)
gordiehowe_add_test(falcon1024_native_test
                    EXAMPLES falcon1024_native
                    SETS rom_falcon_native qrom_falcon_native)
target_link_libraries(falcon1024_native_test sha3)

# The bench executables (bench/cli.h), in the build tree's bench/; each
# takes the set as --falcon-set.
gordiehowe_add_bench(falcon_native_bench
                     EXAMPLES falcon_native falcon1024_native
                     SETS rom_falcon_native qrom_falcon_native)
target_link_libraries(falcon_native_bench sha3)
gordiehowe_add_bench(falcon_emulated_bench
                     EXAMPLES falcon_emulated falcon1024_emulated
                     SETS rom_emu qrom_emu)
target_link_libraries(falcon_emulated_bench sha3)
