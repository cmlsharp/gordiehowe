# SLH-DSA signature possession

The holder proves knowledge of a valid **pure SLH-DSA** signature under a public key. SHA2 and SHAKE each support 128s, 128f, 192s, 192f, 256s and 256f. The default is SHAKE-128s, with a 32-byte public key. The context and message length are public. The default relation also hides the message. To bind a specific message, use the disclosed-message relation. Both produce one native GordieHowe proof. It hides the signature, including the randomizer and tree addresses derived during verification. SHAKE-128s has 7,856 signature bytes. [FIPS 205, §§9–11](https://doi.org/10.6028/NIST.FIPS.205)

## Run

Run the following commands from the repository root in the pinned development shell.

```sh
cmake -S lib -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --target slh_dsa_test slh_dsa_bench -j 2
ctest --test-dir build -R '^SlhDsa\.' --output-on-failure
build/bench/slh_dsa_bench bench --profile v2q --reps 3
```

The file interface takes raw FIPS public-key and signature bytes. These commands use a private 32-byte message and the empty context.

```sh
build/bench/slh_dsa_bench prove --profile v2q --key pk.bin --message msg.bin \
  --signature sig.bin --out proof.bin
build/bench/slh_dsa_bench verify --profile v2q --key pk.bin --message-bytes 32 \
  --proof proof.bin
```

For a nonempty context, pass `--context ctx.bin` on both commands. To disclose the message, add `--disclose-message` when proving and pass `--message msg.bin` when verifying. Verification exits successfully only when the proof accepts. The C++ entry points are `Possession<P>` for standalone use and `assert_signature` for an existing binary domain. [Relation and statement API](slh_dsa.h)

The optional bounded WOTS schedule gives a faster prover for eligible signatures in all twelve parameter sets. The circuit checks the capacity condition privately. [Construction, coverage and measurements](bounded-wots.md)

### Paired Keccak rounds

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

## Cost of the SHAKE-128s relation

The circuit hashes the FIPS pure-mode prefix, context and message with the signature randomizer and public key. It computes the 14 FORS roots from their selected leaves and authentication paths, verifies all seven XMSS layers, and checks the last root against the public key. The secret WOTS+ digit selects the point where its signature block enters the chain. Each chain executes the same 15 hash steps for every digit. At digit 15, the signature block supplies the endpoint directly. The checksum derives from the previous root. Merkle levels use the same private direction bit for both children. [Verification program](shake128s.h)

| Operation | Keccak-f[1600] permutations |
|---|---:|
| Message digest for context length C and message length M in bytes | 1 + floor((50 + C + M) / 136) |
| FORS secret blocks and authentication paths | 14 × (1 + 12) = 182 |
| Compress the 14 FORS roots | 3 |
| Seven WOTS+ signatures | 7 × 35 × 15 = 3,675 |
| Compress the 35 endpoints at each layer | 7 × 5 = 35 |
| XMSS authentication paths | 7 × 9 = 63 |
| **Total for C = 0, M = 32** | **3,959** |

The 128s set has seven WOTS+ layers. Applying the same digit-hiding schedule to 128f, with 22 layers, would require 11,550 WOTS+ steps. All 95,016 Keccak rounds in this example use the existing batched round gadget in a single binary domain. Those states contain 19,003,200 raw trace bytes before witness encoding. The prover needs the encoded signature and message alone as private inputs. It derives the hash states and selections automatically. [Batched Keccak implementation](../../lib/keccak.h)

## Measurements

The benchmark constructs a fresh OpenSSL signature for a private 32-byte message with an empty context. Each trial generates and verifies an ordinary serialized GordieHowe proof. Prover time includes witness generation, commitment and proving. Verifier time includes statement preparation and proof checking. The signing operation and the one-time circuit setup precede the timers.

The table gives medians of three separately randomized proofs per profile on an Apple M2 Pro (one thread, 32 GiB RAM, macOS 15.7.7, Homebrew Clang 21.1.8, OpenSSL 3.6.4, CMake Release). The run on 2026-12-07 used commit `39a8bc81`. CMake used its ARM flags `-mcpu=apple-m1 -march=armv8-a+crypto`. Each profile used one process with the compile cache disabled. Cold setup is graph construction plus compilation. Peak resident memory covers the entire process. Profiles `narrow` and `wide` use V1. The `v2` and `v2q` profiles use V2. The signature suite has FIPS category 1 in every row. [Per-trial timings and sizes](measurements.tsv)

| Profile | Prove (s) | Verify (s) | Proof (bytes) | Cold setup (s) | Peak RSS (GiB) |
|---|---:|---:|---:|---:|---:|
| `narrow` | 2.40 | 0.85 | 675,616 | 97 | 11.5 |
| `wide` | 5.17 | 2.39 | 1,427,800 | 112 | 15.0 |
| `v2` | 2.77 | 0.68 | 303,024 | 105 | 11.8 |
| `v2q` | 5.53 | 1.85 | 622,818 | 121 | 12.7 |

On this host, V2 used 45% of the V1 narrow proof bytes and 80% of its verification time. Its median prover time increased by 16%.

For an x86-64 planning estimate, the paper measured V1 `narrow` SHA3 at 61 and 241 permutations on an AMD EPYC 9754. Its one-core (prove, verify) anchor pairs are (52.4, 16.0) and (198.8, 58.3) ms. The corresponding four-core pairs are (20.6, 6.8) and (72.7, 21.6) ms. Extending the measured time difference linearly to 3,959 permutations gives 3.22 s proving and 0.93 s verifying on one core, or 1.15 s and 0.33 s on four cores. This projects the hash portion over a 16.4× increase from the largest measured size. It omits the SLH address, checksum and selection work and any change in memory behavior. [Paper, Table 6](../../../../gordiehowe.pdf)

## Checks

The quick suite evaluates the same verification program against signatures generated independently by OpenSSL, including an empty message and a 255-byte context. It mutates the key, context, message and several signature components. A native V2 proof test exercises WOTS+ digits 0, 6 and 15.

Run the full integration test separately to accommodate its setup memory. It proves a disclosed message and tests a different key, context, message, corrupted proof, and altered private signature.

```sh
build/gordiehowe/examples/slh_dsa/slh_dsa_test --gtest_also_run_disabled_tests \
  --gtest_filter=SlhDsa.DISABLED_FullSignatureProof
```

This application has C++ relation tests and full proof runs. A Lean equivalence theorem between the circuit and FIPS 205 remains open.
