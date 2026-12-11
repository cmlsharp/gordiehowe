# SLH-DSA signature possession

The holder proves knowledge of a pure FIPS 205 signature under a public key, for any of the 12 SHA2/SHAKE, 128/192/256, f/s parameter sets. The public statement binds the parameter set, key, context, message length and visibility. The message is private by default. Disclosed-message mode binds its exact bytes. A single native GordieHowe proof hides the entire signature, including the randomizer, WOTS+ digits and Merkle addresses. The signing interface in the tests requires OpenSSL 3.5 or later. [FIPS 205, §§9–11](https://doi.org/10.6028/NIST.FIPS.205)

## Run

From the repository root, build once in the pinned development shell. The default signature suite is `SLH-DSA-SHAKE-128s`.

```sh
cmake -S lib -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --target slh_dsa_test slh_dsa_bench -j 2
ctest --test-dir build -R '^SlhDsa\.' --output-on-failure
build/bench/slh_dsa_bench counts --message-bytes 32
build/bench/slh_dsa_bench bench --variant SLH-DSA-SHA2-192f --profile v2 --reps 3
```

The file interface accepts raw FIPS public-key and signature encodings. Add `--context ctx.bin` on both commands for a nonempty context. To disclose the message, add `--disclose-message` to `prove` and replace `--message-bytes 32` with `--message msg.bin` for `verify`. Verification exits successfully when the proof accepts.

```sh
build/bench/slh_dsa_bench prove --variant SLH-DSA-SHA2-256s --profile v2 \
  --key pk.bin --signature sig.bin --message msg.bin --out proof.bin
build/bench/slh_dsa_bench verify --variant SLH-DSA-SHA2-256s --profile v2 \
  --key pk.bin --message-bytes 32 --proof proof.bin
```

Use `Possession<P>(message_bytes, context_bytes, disclose, parameters(name))` for a standalone circuit and `assert_signature` for a composite statement. [C++ relation API](slh_dsa.h)

The optional bounded WOTS schedule gives a faster prover for eligible signatures in all twelve parameter sets. The circuit checks the capacity condition privately. [Construction, coverage and measurements](bounded-wots.md)

## Paired Keccak rounds

For SHAKE variants, `--shake-checkpoint parity` retains the five 64-bit column parities between adjacent Keccak rounds. `--shake-checkpoint pair` omits the entire middle state. Both use a degree-four constraint to verify the second output, support multi-block absorb and squeeze, and preserve the original signature relation. The default `round` retains a full state after every round. Choose the same mode on `bench`, `prove`, and `verify`.

The table gives medians of five accepting proofs for SHAKE-128s, on one Apple M2 Pro core, macOS 15.7.7, 32 GiB RAM, LLVM 21.1.8 Release. All runs use the same V2 classical profile and `GH_ROUND_TARGET=246`, the regular WOTS schedule, and `GH_THREADS=single`. Timings include witness assembly and exclude circuit setup. Memory covers the complete process. [Per-trial measurements](quartic-checkpoints.tsv)

| Relation | Checkpoints | Proof (bytes) | Prove (ms) | Verify (ms) | Peak GiB |
|---|---|---:|---:|---:|---:|
| WOTS+ chain, 15 permutations | round | 32,128 | 9.38 | 2.88 | 0.13 |
| | parity | 29,280 | 14.87 | 3.25 | 0.14 |
| | pair | 28,064 | 219.82 | 3.70 | 0.33 |
| Private XMSS layer, 539 permutations | round | 129,894 | 310.12 | 94.40 | 2.28 |
| | parity | 106,758 | 466.90 | 83.70 | 2.61 |
| | pair | 98,438 | 8,841.34 | 105.40 | 6.06 |
| Full possession, 3,959 permutations | round | 317,478 | 2,603.43 | 656.20 | 11.90 |
| | parity | 253,846 | 4,007.35 | 618.90 | 16.79 |

On the complete signature, five parities save 63,632 bytes (20.0%) and add 1.40 seconds of proving. Verification takes 37 ms less. The full `pair` setting has measurements through one private XMSS layer. Reproduce the full parity row with the following command.

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/slh_dsa_bench bench \
  --profile v2 --variant SLH-DSA-SHAKE-128s --component full \
  --shake-checkpoint parity --reps 5
```

## What the circuit checks

The circuit evaluates pure-mode `H_msg` over the signature randomizer, both public-key halves, the domain-separation octets, context and message. It parses the digest into FORS leaf indices, a hypertree index and its initial XMSS leaf. It reconstructs every FORS root and every signed XMSS layer, including the Winternitz checksum, and equates the last root to `PK.root`. A single XOR-mask swap handles each private Merkle direction. FORS indices and tree addresses are bit strings, including the full 64-bit tree index of 256f. [Verification code](verification.h)

SHAKE uses the full 32-byte address. SHA2 uses the FIPS 22-byte compressed address. Every SHA2 `F` uses SHA-256. Category 1 uses SHA-256 for the remaining hashes, while categories 3 and 5 use SHA-512 for `H`, `T` and the digest/MGF1. The circuit proves the compression of `PK.seed || 0…0` once per required word width, then continues each tweakable hash from that state with the original total bit length in its padding. The seed state comes from the public key. SHA2 WOTS calls at one step share one set of vectorized constraints across all chains. [SHA-2 constraints](../../lib/sha2.h) and [FIPS 180-4, §§4–6](https://doi.org/10.6028/NIST.FIPS.180-4)

A private WOTS digit `d` selects the signature block at step `d`. The 15-slot schedule supports every possible digit and exposes fixed circuit dimensions. When `d = 15` the block is already the endpoint. Removing all slots before `d` from a circuit selected by the prover would reveal the digits. A private packed schedule would need to constrain its routing, addresses, endpoints and worst-case capacity. If `C` is the sum of `15 − digit` over the message nibbles, the actual number of steps including the checksum chains is `C + 45 − digitSum₁₆(C)`. Its maximum over `0 ≤ C ≤ 30n` is 510, 750 or 990 for 16-, 24- or 32-byte `n`, respectively. A universal packed schedule therefore saves just 15 slots per WOTS signature in the worst case. The f variants prove more XMSS layers than the s variants, accounting for much of the observed work.

## Cost by parameter set

The following counts are exact for a 32-byte message and empty context. The `counts` command reconstructs the public root from an independent OpenSSL signature under both the shared-prefix and direct full-hash calculations. “Direct” counts both seed blocks and suffix blocks each time.

| Variant | Signature (bytes) | Keccak-f | SHA-256 | SHA-512 | Direct SHA2 blocks | V2 prover (s) |
|---|---:|---:|---:|---:|---:|---:|
| SHAKE-128s | 7,856 | 3,959 | 0 | 0 | — | 2.8 measured |
| SHA2-128s | 7,856 | 0 | 3,999 | 0 | 7,926 | 9.1 measured |
| SHAKE-128f | 17,088 | 11,963 | 0 | 0 | — | 8.4 projected |
| SHA2-128f | 17,088 | 0 | 12,082 | 0 | 23,952 | 27.4 projected |
| SHAKE-192s | 16,224 | 5,748 | 0 | 0 | — | 4.0 projected |
| SHA2-192s | 16,224 | 0 | 5,373 | 379 | 11,431 | 14.4 projected |
| SHAKE-192f | 35,664 | 17,421 | 0 | 0 | — | 12.2 projected |
| SHA2-192f | 35,664 | 0 | 16,864 | 561 | 34,639 | 41.4 projected |
| SHAKE-256s | 29,792 | 8,577 | 0 | 0 | — | 6.0 projected |
| SHA2-256s | 29,792 | 0 | 8,063 | 527 | 17,031 | 21.3 projected |
| SHAKE-256f | 49,856 | 17,802 | 0 | 0 | — | 12.5 projected |
| SHA2-256f | 49,856 | 0 | 17,121 | 704 | 35,344 | 42.8 projected |

The measurements used an Apple M2 Pro, 32 GiB, one thread, Clang 21.1.8, OpenSSL 3.6.4, a Release build, and no persistent compile cache. Times include witness generation, commitment and proving. Circuit construction and compilation are separate, reusable setup. The median of three December 7 SHAKE-128s ROM trials was 2.77 s proving and 0.68 s verifying, with a 303,024-byte proof. One completed December 9 SHA2-128s ROM trial took 9.07 s to prove and 3.39 s to verify, with a 242,592-byte proof. Cold SHA2 setup took 221 s and the process reached 16.3 GiB RSS during the next repetition, when a 16 GiB guard stopped the run. The proof profile determines the argument’s security independently of the signature category. [SHA2 timings and sizes by trial](measurements_variants.tsv)

For each remaining SHAKE suite, the projection scales the SHAKE-128s time by its permutation count divided by 3,959. The SHA2 projection scales its own 128s time by `(SHA256 + 2.5275 × SHA512) / 3999`. The factor is the ratio of committed per-block trace bits, `(920 × 64) / (728 × 32)`. These are workload projections for warm single-core proving. Tableau dimensions, compiler placement and memory pressure can change the scaling. Proof bytes and cold setup are reported for the two measured full circuits only.

### What the optimization buys

For SHA2-128s, sharing the constrained seed removes 3,927 of 7,926 compression calls. In an isolated 15-step private-digit WOTS+ chain, this changes 30 SHA-256 compressions to 16. Over three V2 runs, median witness generation fell from 2.436 to 1.189 ms, full online proving from 31.87 to 27.02 ms, and proof size from 32,300 to 26,716 bytes. SHA2-128f also shares the full first block of the two MGF1 counters. [Raw trials](measurements_variants.tsv)

At full SHA2-128s scale the scalar, shared-prefix implementation measured 9.93 s proving, 3.67 s verification, 242,432 bytes and 261 s cold setup. Grouping independent WOTS calls by step produced the full measurements above. Use `--scalar-wots` to compare the two layouts with the current compiler. In the 192-bit parameter sets, the checksum tree carries an unpaired partial sum forward, saving 16 additions of zero per XMSS layer.

```sh
build/bench/slh_dsa_bench bench --profile v2 --variant SLH-DSA-SHA2-128s --component chain --uncached-seed --reps 3
build/bench/slh_dsa_bench bench --profile v2 --variant SLH-DSA-SHA2-128s --component chain --reps 3
```

## Earlier SHAKE-128s profile comparison

The table gives medians of three separately randomized proofs per profile on an Apple M2 Pro (one thread, 32 GiB RAM, macOS 15.7.7, Homebrew Clang 21.1.8, OpenSSL 3.6.4, CMake Release). The run on 2026-12-07 used commit `39a8bc81`. CMake used its ARM flags `-mcpu=apple-m1 -march=armv8-a+crypto`. Each profile used one process with the compile cache disabled. Cold setup is graph construction plus compilation. Peak resident memory covers the entire process. Profiles `narrow` and `wide` use V1. The `v2` and `v2q` profiles use V2. The signature suite has FIPS category 1 in every row. [Per-trial timings and sizes](measurements.tsv)

| Profile | Prove (s) | Verify (s) | Proof (bytes) | Cold setup (s) | Peak RSS (GiB) |
|---|---:|---:|---:|---:|---:|
| `narrow` | 2.40 | 0.85 | 675,616 | 97 | 11.5 |
| `wide` | 5.17 | 2.39 | 1,427,800 | 112 | 15.0 |
| `v2` | 2.77 | 0.68 | 303,024 | 105 | 11.8 |
| `v2q` | 5.53 | 1.85 | 622,818 | 121 | 12.7 |

## Checking the proof implementation

The quick suite checks all twelve suites against independently generated OpenSSL signatures. Each suite rejects changes to the randomizer, FORS signature, WOTS signature, XMSS authentication path, public seed, message and context. Native V2 checks cover WOTS digits 0, 6 and 15, SHA-256/SHA-512 continuation from a public prefix, and three simultaneous SHA-256 outputs. Each altered expected digest must reject the honest proof. [Tests](slh_dsa_test.cc)

The complete disclosed-message negative test passed for SHA2-128s on December 9 (261.5 s, 18.1 GiB peak RSS) and for SHAKE-128s in the earlier December 7 run. Each test changes the key, context, disclosed message, proof bytes and private signature. Run these memory-intensive tests separately from parallel suites.

```sh
build/gordiehowe/examples/slh_dsa/slh_dsa_test --gtest_also_run_disabled_tests \
  --gtest_filter='SlhDsa.DISABLED_Full*'
```

The `--component layer` benchmark checks layer zero of a real signature with visible boundary states. A SHA2-256f layer used 1,006 SHA-256 and 23 SHA-512 compressions. A V2 proof verified in 0.90 s, required 2.29 s for online proving, and occupied 134,656 bytes. That timed layer ran while a separate test compiled on the same machine. [Component measurements](measurements_variants.tsv) `--component chain` checks one private-digit chain. Only `--component full` measures the complete possession relation. A Lean equivalence theorem for the SLH-DSA circuit remains open.
