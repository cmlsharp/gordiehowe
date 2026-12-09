# An issued-wallet aggregation benchmark

On one Apple M2 Pro core, the V2 ROM prototype accepted a block of **256 independently issued signed wallet proofs**. The inputs occupied 32,419,360 bytes. The entire aggregate occupied **32,582,538 bytes**, a **0.50% expansion**. The producer took **15.06 s** and verification took **13.38 s**. This implementation measures the cost of moving four Merkle hashes per wallet into a common GH proof. The updated direct Boolean circuit estimate for the full block is 2.43 MiB with expected shared Merkle paths. This measurement covers the path subcircuit. [Article and assumptions](folding-and-aggregation.pdf)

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
