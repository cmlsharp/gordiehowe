# SLH-DSA signature possession

The holder proves knowledge of a valid **pure SLH-DSA-SHAKE-128s** signature under a public 32-byte key. The context and message length are public. The default relation also hides the message. To bind a specific message, use the disclosed-message relation. Both produce one native GordieHowe proof and keep the entire 7,856-byte signature, including its randomizer and tree addresses, private. HashSLH-DSA and the other FIPS parameter sets are outside this implementation. [FIPS 205, §§9–11](https://doi.org/10.6028/NIST.FIPS.205)

## Run

From the repository root, in the pinned development shell:

```sh
cmake -S lib -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --target slh_dsa_test slh_dsa_bench -j 2
ctest --test-dir build -R '^SlhDsa\.' --output-on-failure
build/bench/slh_dsa_bench bench --profile v2q --reps 3
```

The file interface takes raw FIPS public-key and signature bytes. For example, for a private 32-byte message and the empty context:

```sh
build/bench/slh_dsa_bench prove --profile v2q --key pk.bin --message msg.bin \
  --signature sig.bin --out proof.bin
build/bench/slh_dsa_bench verify --profile v2q --key pk.bin --message-bytes 32 \
  --proof proof.bin
```

For a nonempty context, pass `--context ctx.bin` on both commands. To disclose the message, add `--disclose-message` when proving and pass `--message msg.bin` when verifying. Verification exits successfully only when the proof accepts. The C++ entry points are `Possession<P>` for standalone use and `assert_signature` for an existing binary domain. [Relation and statement API](slh_dsa.h)

## Cost of the relation

The circuit hashes the FIPS pure-mode prefix, context and message with the signature randomizer and public key. It reconstructs all 14 FORS trees and all seven XMSS layers, then checks the last root against the public key. The secret WOTS+ digit selects the point where its signature block enters the chain. All 15 hash positions execute at fixed addresses, including when the digit is 0 or 15. The checksum derives from the previous root. Merkle levels use the same private direction bit for both children. [Verification program](shake128s.h)

| Operation | Keccak-f[1600] permutations |
|---|---:|
| Message digest for context length C and message length M in bytes | 1 + floor((50 + C + M) / 136) |
| FORS secret blocks and authentication paths | 14 × (1 + 12) = 182 |
| Compress the 14 FORS roots | 3 |
| Seven WOTS+ signatures | 7 × 35 × 15 = 3,675 |
| Compress the 35 endpoints at each layer | 7 × 5 = 35 |
| XMSS authentication paths | 7 × 9 = 63 |
| **Total for C = 0, M = 32** | **3,959** |

All 95,016 Keccak rounds in this example use the existing batched round gadget in a single binary domain. The prover needs the encoded signature and message alone as private inputs. It derives the hash states and selections automatically. [Batched Keccak implementation](../../lib/keccak.h)

## Measurements

The benchmark constructs a fresh OpenSSL signature for a private 32-byte message with an empty context. Each trial generates and verifies an ordinary serialized GordieHowe proof. Prover time includes witness generation, commitment and proving. Verifier time includes statement preparation and proof checking. The signing operation and the one-time circuit setup precede the timers.

## Checks

The quick suite evaluates the same verification program against signatures generated independently by OpenSSL, including an empty message and a 255-byte context. It mutates the key, context, message and several signature components. A native V2 proof test exercises WOTS+ digits 0, 6 and 15.

Run the full integration test separately to accommodate its setup memory. It proves a disclosed message and tests a different key, context, message, corrupted proof, and altered private signature.

```sh
build/gordiehowe/examples/slh_dsa/slh_dsa_test --gtest_also_run_disabled_tests \
  --gtest_filter=SlhDsa.DISABLED_FullSignatureProof
```

This application has C++ relation tests and full proof runs. A Lean equivalence theorem between the circuit and FIPS 205 remains open.
