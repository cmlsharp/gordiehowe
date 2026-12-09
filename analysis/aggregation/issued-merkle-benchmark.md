# An issued-wallet aggregation benchmark

On one Apple M2 Pro core, the V2 ROM prototype accepted a block of **256 independently issued signed wallet proofs**. The inputs occupied 32,419,360 bytes. The entire aggregate occupied **32,582,538 bytes**, a **0.50% expansion**. The producer took **15.06 s** and verification took **13.38 s**. This implementation moves four Merkle hashes per wallet into a common GH proof. For a complete verifier circuit with Boolean hashes, a 4,096-cell terminal and all public layout metadata, the estimate is 2,370,688 bytes or 13.70× compression. [Article and assumptions](folding-and-aggregation.pdf)

## What verification checks

The block pins the wallet program, research network, ordered public keys and payment IDs. Its producer receives the serialized proofs. Each wallet proves knowledge of the SHA-256 payment preimage and an ML-DSA-44 authorization on the same ID. The block verifier replays the wallet's canonical decoder, Fiat–Shamir transcript, field checks, odd-field Merkle opening, fork/join and seal under that wallet's public statement. From its binary-field opening the verifier computes the original salted column hashes and query positions.

In each binary Merkle tree the verifier finds the first queried leaf with four consecutive siblings outside the queried subtree. The block supplies the top digest in place of these four siblings. The verifier hashes the remaining edges up to the wallet's original root. One ordinary V2 GH proof then proves knowledge of the missing siblings across all wallets using the four correctly ordered SHA-256 nodes per leaf. If a wallet has no such path, the packet keeps its full opening and uses a fixed dummy leaf and top in the circuit. Decoding and parameter selection derive from the verifier's own replay. [Packet verifier](../../lib/gordiehowe/folding/issued_merkle_block.h) · [Hash circuit](../../lib/gordiehowe/folding/merkle_path_circuit.h)

The header contains an eight-byte magic/version, the wallet count and path depth. Each wallet carries a 32-bit length, its proof with the binary authentication digests removed, the surviving digests in native order and a replacement top when applicable. A length-prefixed GH proof ends the packet. Its statement binds the ordered public inputs, circuit, selected domain and packet prefix. All 256 paths were eligible in this run. The four-to-one replacements saved 24,576 bytes. Framing cost 1,044 bytes and the median new proof cost 186,710 bytes.

## Measurements

| Wallets | Input bytes | Complete packet bytes | Producer | Verify |
|---:|---:|---:|---:|---:|
| 1 | 127,308 | 150,850 | 35.9 ms | 28.3 ms |
| 16 | 2,027,456 | 2,083,528 | 536 ms | 437 ms |
| 256 | 32,419,360 | 32,582,538 | 15.06 s | 13.38 s |

Each row is the median of three single-threaded runs using fresh outer proof randomness on the same issued wallets. The producer time includes validating the received proofs. At 256 wallets, separate native verification took 5.42 s and one-time outer compilation took 68.26 s. Wallet issuance and compilation precede the producer timer. Removing all remaining wallet proof bytes and proving the verifier's complete computation are open implementation steps. The Lean path theorem checks the algebra of reconstructing each opening with the same private siblings and public directions. The article gives the outer extraction theorem and the exact signed-wallet frontend assumptions. [Raw runs](issued-merkle-bench.csv) · [Lean path theorem](../../formal/GordieHowe/ProofSystem/Folding/MerklePathCut.lean)

```sh
cmake --build build --target aggregation_issued_bench
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench bench \
  --profile v2 --lanes 256 --depth 4 --reps 3
```


## Two-field aggregate on issued wallets

The `--quadratic` backend sends both committed roots, reconciles the shared sibling bits, runs the ordinary one-layer GKR in both 32-byte fields, and recursively opens the same commitments. The verifier rebuilds the public SHA-256 equations from each leaf, direction and top digest. All other wallet checks run natively. Each selected edge hashes a 65-byte message with two SHA-256 compression calls.

With two consecutive edges from each of eight signed wallets, the input occupied 1,013,120 bytes, the common outer proof 728,992 bytes, and the whole packet 1,741,908 bytes. Median producer and verifier times were 8.479 s and 1.308 s on one Apple M2 Pro thread, including public circuit construction on both sides. Issuance precedes the timer. The fixed seed gives reproducible sizes and the benchmark runs each case three times. [All 12 measurements](quadratic-issued-paths.csv)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench bench \
  --profile v2 --quadratic --lanes 8 --depth 2 --reps 3 --seed 41
```

## Entire Merkle openings on issued wallets

The block producer removes every sibling digest from the chosen domain of each issued proof. The verifier replays each residual, derives the opened leaf digests and query positions, then constructs one common GH circuit. Each visited parent contributes two SHA-256 compressions. A parent output feeds the next hash through the same digest wires. The block statement binds the surviving packet bytes, application and ordered wallet statements. [Block verifier](../../lib/gordiehowe/folding/issued_merkle_forest.h) · [Circuit](../../lib/gordiehowe/folding/merkle_forest_circuit.h)

| Wallets | H parents | Removed siblings | Input bytes | Outer GH bytes | Entire packet | Produce | Verify |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 286 | 253 | 126,828 | 104,486 | 223,242 | 12.49 s | 11.85 s |
| 8 | 2,264 | 2,000 | 1,013,120 | 265,206 | 1,214,378 | 115.44 s | 107.07 s |
| 16 | 4,515 | 3,987 | 2,028,096 | 377,272 | 2,277,868 | 274.59 s | 249.99 s |

These are single runs on one M2 Pro thread with seed 41. At 16 wallets, compilation consumed 261.61 s on the producer and 244.48 s on the verifier. The complete run peaked at 15.77 GiB. Fresh blocks change the query positions and circuit. The 16-wallet construction removed 127,584 bytes, leaving the new packet 249,772 bytes larger than its inputs. Lean proves equivalence to the native compressed-opening predicate for arbitrary tree shapes, roots, leaf lists and sibling lists. [Lean theorem](../../formal/GordieHowe/ProofSystem/Folding/MerkleForest.lean) · [Raw measurements](issued-merkle-forest.csv)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench multiproof \
  --profile v2 --seed 41 --lanes 1 --domain 2 --check-binding
```

The domain argument selects the odd field with 0, the binary field with 1 and both with 2.

For the one-wallet run with both domains, 585 parents authenticated 504 siblings. The original 126,828 bytes became a 254,106-byte packet including a 143,382-byte outer proof. The cold single-core times were 29.08 s and 26.27 s. Changing a byte of the outer proof caused rejection.
