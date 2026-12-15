# Packed two-field aggregation of issued V2 wallets

The two modes produce standalone packets for the signed V2 ROM program. The verifier takes the packet, the ordered public statements and the agreed program and mode. The miner needs the issued proofs. It never needs a wallet witness or signing key. All sizes here count complete packets. Each side of the comparison excludes the same 1,344 bytes of public key and payment ID per wallet.

## Running the experiment

On x86-64 Linux with Nix flakes, run the [build and experiment script](../../scripts/run_packed_wallet.sh) from the repository root. It builds just the benchmark and dependencies in Release mode. Pass `--plan` to check memory without compiling the wallet circuit or issuing any proofs.

```sh
nix develop -c scripts/run_packed_wallet.sh --rounds --lanes 256 --plan
nix develop -c scripts/run_packed_wallet.sh --rounds --lanes 256 --out run-rounds
```

Omit `--rounds` for the faster `--packed-wallet` protocol. Use `--lanes 1` to test the build. The output path must be new. Omitting `--out` creates a unique directory. The [runner](run_packed_wallet.py) defaults to `GH_THREADS=multi`, sets `GH_ROUND_TARGET=246` and issues independent wallets serially at seed 41. To aggregate archived wallets, replace `--lanes 256` with `--wallet-list paths.txt --statements-in payments.st`. The manifest contains one proof path per line relative to the manifest. Statements are concatenated in the same order.

The runner records the preflight, executable digest and environment in `plan.json`. It saves the verified packet as `block.bin` and public statements as `block.st`. A second process reopens these two files without the original proofs. The runner compares the measured lengths and dimensions with the independent [Python model](packed_wallet_model.py), checks both acceptance records and writes `result.json`. Raw logs include proof digests for generated wallets and elapsed times at each stage. RSS covers the whole process including setup. Production time excludes wallet issuance and one-time compilation.

To verify the smaller format directly, use the following command with the same build and public parameters.

```sh
GH_THREADS=multi GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench \
  private-leaves --profile v2 --packed-rounds \
  --verify-in run-rounds/block.bin --statements-in run-rounds/block.st
```

## Complete packet measurements

At 32 wallets the smaller aggregate went from **4,056,128 to 1,439,308 bytes**, saving **64.5%**. The two-field version without early GKR saves 62.5% and was faster to produce. Both expand a single proof, since one wallet bears the entire cost of both openings. The [measurements](issued-packed-wallet.csv) include the exact wire breakdown, both RSS readings, timings and file digests.

| Protocol | Wallets | Input bytes | Packet bytes | Prove (s) | Fresh verify (s) | Producer / verifier RSS (GB) |
|---|---:|---:|---:|---:|---:|---:|
| [Packed H](issued-packed-h.md) | 1 | 126,828 | 373,332 | 1.75 | 0.12 | 2.24 / — |
| Packed wallet | 1 | 126,828 | 659,676 | 3.78 | 0.35 | 1.12 / 0.83 |
| Packed rounds | 1 | 126,828 | 653,052 | 8.05 | 0.49 | 1.69 / 0.93 |
| Packed wallet | 8 | 1,013,120 | **975,468** | 37.59 | 3.10 | 3.30 / 1.27 |
| Packed rounds | 8 | 1,013,120 | 1,028,012 | 60.15 | 4.19 | 5.13 / 1.43 |
| Packed H | 32 | 4,056,128 | 3,577,300 | 31.86 | 1.69 | 3.01 / — |
| Packed wallet | 32 | 4,056,128 | 1,519,532 | 110.66 | 13.16 | 9.13 / 2.63 |
| Packed rounds | 32 | 4,056,128 | **1,439,308** | 289.33 | 22.07 | 14.11 / 3.18 |

The runs used the signed V2 ROM profile on a 12-core Apple M2 Pro with 32 GiB, macOS arm64, Clang 21.1.8, Release, `GH_ROUND_TARGET=246` and `GH_THREADS=multi` with up to 12 threads. These are single runs with other builds and tests active, especially during the early-round run. Treat the times as indicative. One-wallet results use the archived seed-41 fixture. The 8- and 32-wallet inputs matched the corresponding proof digests and public statements from the earlier 256-wallet benchmark. A separate process verified every saved packet. The 32 public statements use 43,008 bytes outside each packet.

**Batch size matters.** At eight wallets, the larger shared proof for the early rounds costs more than the savings on the retained messages. Packed wallet saves 37,652 bytes, while packed rounds expands the inputs by 14,892 bytes. At 32 wallets, packed rounds saves another 80,224 bytes over packed wallet. Table sizes round up to powers of two, so the advantage can change at a padding boundary.

For 32 wallets with early rounds the 383,500-byte prefix, 1,088 bytes of roots and counts, 452,096-byte odd proof and 602,624-byte binary proof sum to the measured total. This run authenticated 117,612 SHA compressions and 10,848 private XOF heads. The model predicted 1,440,588 bytes. The exact number of Merkle siblings depends on the transcript. A fresh build from the server bundle verified the same 32-wallet file in 15.98 seconds on the same Mac and rejected it after swapping the first two statements.

## 256-wallet preflight

The 256-wallet numbers below are **projections**. The reference input is the actual 32,411,264 bytes from the [256-wallet packed H benchmark](issued-packed-h.md). The expected column uses the expected number of siblings for each sampled tree, rounded up. The longest-path bound holds the circuit dimensions and query schedule fixed.

| Item | `--packed-wallet` | `--packed-rounds` |
|---|---:|---:|
| Framing and retained messages | 4,018,188 | 3,067,916 |
| Two roots and 256 cross-field counts | 1,088 | 1,088 |
| Odd proof | 578,016 | 578,016 |
| Binary proof | 745,216 | 751,456 |
| **Expected total bytes** | **5,342,508** | **4,398,476** |
| Total bytes with maximum Merkle paths | 5,377,420 | 4,436,940 |
| **Input / expected packet** | **6.07×** | **7.37×** |
| Prover admission estimate | 67.90 GB | 118.19 GB |

The [earlier 18.61× model](issued-packed-h.md#projection-for-the-entire-verifier) assumes nearly all verifier arithmetic is private. Its hypothetical total of 1,744,928 bytes is smaller than the retained messages alone here. The executable modes use native replay for the initial phase, batch proofs, GKR circuit-weight generation, packing measurements, evaluation sumcheck rounds and final seal. In the smaller format, 308 public round challenges alone occupy 1,261,568 bytes for 256 wallets. Removing them requires proving their use in the circuit weights and subsequent opening coefficients.

### What still travels with every wallet

The prefix starts with an eight-byte version marker and a four-byte wallet count. All following per-wallet lengths are fixed by the signed V2 layout.

| Retained bytes per wallet | Two fields | Two fields plus early rounds |
|---|---:|---:|
| Seed, phase messages, batches, wallet roots and packing measurements | 3,296 | 3,296 |
| Evaluation sumchecks and seal | 672 | 672 |
| Four response checkpoints | 384 | 384 |
| Single-hand messages in the original encoding | 11,344 | 0 |
| 308 round challenges | 0 | 4,928 |
| 31 terminal challenges, adjusted messages and second evaluations | 0 | 1,488 |
| Two final first evaluations | 0 | 32 |
| 31 public layer keys | 0 | 992 |
| Two GKR checkpoints | 0 | 192 |
| **Total** | **15,696** | **11,984** |

The smaller packet saves **3,712 bytes per wallet** before the change in the shared proof. At 256 wallets that removes 950,272 bytes from the prefix. The model charges another 6,240 bytes for the change in proof dimensions. Even with an arbitrarily large group and zero shared-proof cost, 11,984 bytes per wallet caps this format at roughly 10.56× on the reference inputs.

### Admission and working sets

The [C++ admission check](../../lib/gordiehowe/folding/packed_wallet_block.h) and Python model independently limit projected prover RAM to **256,000,000,000 bytes**, excluding compilation. Both use worst-case row counts before reading wallet proofs. The packed source remains resident across the two proofs. The odd table and tree are released before generating public binary coefficients. The estimate takes the maximum of the following live allocations, adds 25% plus 8 GB, then reserves 4 GB for worker scratch and fixed setup plus 8 or 16 MB per wallet for planning and replay.

- The odd phase budgets the binary tape plus 256 bytes per padded Goldilocks entry for values, encoding, Merkle tree, transforms and full-width working vectors.
- The hash reduction budgets the binary tape plus one 32-byte coefficient per port and 128 more bytes per padded row. A verifier reads the row messages first and generates the final weighted port row directly, using one coefficient per row to account for both the sumcheck selector and the final fold.
- The binary opening budgets the tape, one transform coset, its twiddles, the first child, weights and the encoded child tree. Subsequent transforms reuse this space.

With `--rounds` at 256 wallets, at most 524,288 rows contain 4,294,967,296 four-byte words. The 17.18 GB binary tape and 64.42 GB of port coefficients dominate the reduction. Both formats use 134,217,728 eight-byte odd entries. Input layout checks, padding and the field domains impose additional dimension limits. Leave room for the OS and other processes. The admission check bounds a model, and does not measure free server RAM.

## What the shared proof checks

The [plan](../../lib/gordiehowe/folding/packed_wallet_plan.h) first replays the original wallets with complete openings. From the retained parts, both parties then replay the same native verifier with explicitly deferred checks. Each SHA segment starts at the native chaining state and buffered prefix. Its continuation is a 32-byte state and a 64-byte slot for the public partial block with canonical zero padding. The circuit binds the segment length, all intervening compressions and any public suffix bytes. Native replay therefore derives the commitment roots, column positions and opening challenges from the same transcript. The ordinary wallet verifier has no deferred checks.

- **Both response arrays in both fields.** The proof binds all H and E values to their SHA transcripts, verifies the final evaluation sumcheck identities, and checks both interpolation equations at all 49 odd and 34 binary queries. The linear forms use the transpose of the native interpolation map with the higher-degree H correction.
- **Both Merkle openings.** The proof commits to nonces and completed columns, including the two solved values. It constrains the required witness prefix to the native subfield. The ordered positions determine the compressed path layout. The SHA circuit checks every leaf, required sibling combination and root, including the public tags, padding and split child bytes. Canonical full-width values uniquely determine the native run encoding, so the aggregate carries no run headers.
- **Shared bit representations.** [Goldilocks commitments](../../lib/gordiehowe/folding/packed_gold_opening.h) use 32 rows of base-field values and expansion four. Each 64-bit limb uses 64 Boolean cells and one quotient. The equation $(32-\mathrm{popcount}(\mathrm{high}))t=\mathrm{low}$ excludes noncanonical limbs. Two Frobenius-related evaluations check base-field membership. A product sumcheck reduces the odd equations to an opening on the same source. The binary side uses [32-bit subfield words](issued-packed-h.md#packing-and-streaming). Both roots precede the cross-field fingerprint challenge. The 256 integer counts are checked by a random linear combination in the odd field and by parity in the binary field.
- **Early single-hand GKR rounds with `--rounds`.** Each [combined row](../../lib/gordiehowe/folding/packed_sha_rows.h) contains three SHA compressions and one cSHAKE256 invocation on a key and wallet seed. The fixed customization block is public. A snapshot reuses the completed SHA blocks and authenticates the remaining bytes with the absolute transcript length. The first 16 XOF bytes give a public field challenge, and the full first 32 bytes feed the next transcript write. This checks 308 pair challenges and 31 terminal challenges per wallet. The 31 keys for the layer combinations remain public so native replay can also draw all assertion weights.

### Replacing a layer's messages

For each layer, let $A$ denote its first masked evaluation on an intermediate layer and zero on the last layer. Let $B$ be its second masked evaluation. Native replay substitutes zero for the hidden pairs and intermediate first evaluations. The difference in its incoming claim is the preceding $A$, or zero for the first layer. Starting with that difference $D$, the proof enforces each round's update

$$D \gets z^2D + (1-z^2)c_0 + zc_1.$$

For the nonzero challenge $r$, the aggregate carries $d'$ satisfying

$$r d' = r d + D - A B.$$

This preserves the layer's terminal right hand side. The final pair remains public, preserving the input claim. With $z$, $r$ and $B$ public, the [two-field equations](../../lib/gordiehowe/folding/packed_wallet_forms.h) are affine in the hidden message bits. An intermediate $A$ participates in both its own layer and the next layer. All hidden values use the exact bytes hashed by the challenge circuit.

The aggregate uses a distinct protocol version for each mode. The smaller format handles challenges accepted on their first field draw. An issued wallet that needs a rejection draw in a hidden point can use `--packed-wallet` instead. This is an unmasked research protocol for public issued proofs. The combined construction has no end-to-end Lean proof or concrete security bound.
