# Folding SHA-256 with a packed GH commitment

The public inputs are a SHA-256 digest and a fixed message length. The prover supplies a preimage, and the verifier receives one proof containing a coded commitment to all padded message blocks and compression traces. The protocol supports a power-of-two number of padded blocks from 1 through 256. The transcript reveals linear functions of the source and has no zero-knowledge claim.

Each compression has 23,296 quadratic bit equations. A sumcheck over block indices and another over gate indices leave three operands at one pair of evaluation points. The verifier mixes those three claims with the IV, block-to-block chaining, padding and digest equalities. It derives the linear maps from the native SHA-256 compression. A word in the 16-bit subfield has bit coordinates given by its trace-dual basis. This turns the mixed bit equation into sixteen linear forms over the outer field. Two additional forms check subfield membership. The 32-byte RS/Merkle root precedes all sumcheck challenges. After the prover reveals the eighteen values, fresh challenges batch them into a single recursive code opening. [Compression and sumchecks](../../lib/gordiehowe/folding/sha256_block_fold.h) · [Packed opening and boundary equations](../../lib/gordiehowe/folding/sha256_packed_fold.h)

The table gives medians from five proofs per row on one M2 Pro core, macOS 15.7.7, LLVM 21.1.8 Release. The folded proof uses a 256-bit binary field, SHA-256, expansion of at least eight, exact distinct-column counts and a 256-cell terminal. The stock V2 classical proof uses the same message and digest, a 128-bit binary field, and the 246 half-bit round target. The two configurations have different security analyses. Times include witness generation and exclude public circuit setup. The first folded run in each process builds the public affine map. [All per-trial measurements](sha256-packed-fold.csv)

| Blocks | Raw step trace (B) | Coded fold (B) | Prove / verify (ms) | Stock V2 (B) | Prove / verify (ms) |
|---:|---:|---:|---:|---:|---:|
| 1 | 3,008 | 85,440 | 28.50 / 24.09 | 14,940 | 1.45 / 0.59 |
| 8 | 24,064 | 174,656 | 53.70 / 32.75 | 21,374 | 4.00 / 1.13 |
| 32 | 96,256 | 207,104 | 148.78 / 64.04 | 33,010 | 10.35 / 1.98 |
| 64 | 192,512 | 269,696 | 292.86 / 111.84 | 42,018 | 18.50 / 3.23 |
| 128 | 385,024 | 294,464 | 550.66 / 192.39 | 54,900 | 37.06 / 6.30 |
| 256 | 770,048 | 318,208 | 1,110.27 / 354.40 | 74,198 | 68.30 / 12.92 |

At 256 blocks the coded fold is 2.42 times smaller than the raw trace. Stock V2 is another 4.29 times smaller. The sixteen packed forms solve the bit-authentication problem, but the recursive code opening dominates these proof sizes. These runs establish native acceptance and tamper rejection. A Fiat–Shamir knowledge or privacy theorem for this combination remains open. [Positive, negative and padding tests](../../lib/gordiehowe/bench/hash_comparisons/sha256_packed_fold_test.cc)

## Opening the fold with the ordinary V2 commitment

The `evaluation` backend uses the same 128-bit field and V2 evaluation prover as stock GH. Its verifier enforces subfield membership on every witness row, including the padded last row. This removes the two separate membership forms. It absorbs the sixteen trace-dual evaluations into the transcript, samples a fresh mixing vector, and authenticates the resulting linear equation with one ordinary V2 opening. The layout search uses the compiler's exact $2^{-123}$ per-round target and charges the subfield test. The step sumchecks and public linear evaluations remain unmasked. [Native evaluation prover and verifier](../../lib/gordiehowe/folding/sha256_packed_evaluation.h)

| Blocks | Folded V2 bytes | Stock V2 bytes | Folded prove / verify (ms) | Evaluation code (dimension, length, opened columns) |
|---:|---:|---:|---:|---|
| 1 | 11,818 | 14,940 | 19.31 / 16.30 | 64, 2,048, 25 |
| 8 | 18,854 | 21,374 | 35.66 / 20.11 | 128, 4,096, 25 |
| 32 | 29,236 | 33,010 | 91.13 / 31.35 | 256, 8,192, 26 |
| 64 | 37,896 | 42,018 | 163.82 / 47.94 | 512, 16,384, 26 |
| 128 | 48,368 | 54,900 | 313.28 / 83.07 | 512, 16,384, 26 |
| 256 | 65,348 | 74,198 | 638.77 / 146.39 | 1,024, 32,768, 26 |

At 256 SHA-256 blocks the native opening saves **8,850 bytes (11.9%)**. The folded prover costs 0.64 seconds versus 0.068 seconds for stock V2. Its verifier costs 0.146 seconds versus 0.013 seconds. Each row uses five serialized, independently verified proofs on the same inputs as the first table. The stock construction provides zero knowledge. The folded protocol is intended for public computations, including hashes inside an outer verifier.

```sh
cmake --build build --target sha256_packed_fold_test sha256_packed_fold_bench aggregation_hash_bench
ctest --test-dir build -R 'Sha256PackedFold\.' --output-on-failure
GH_THREADS=single build/bench/sha256_packed_fold_bench bench --blocks 256 --reps 5
GH_THREADS=single build/bench/sha256_packed_fold_bench bench --blocks 256 --reps 5 --opening evaluation
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_hash_bench bench \
  --profile v2 --seed 41 --blocks 256 --reps 5
```
