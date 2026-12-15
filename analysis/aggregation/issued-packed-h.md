# Packed commitments for signed V2 wallet proofs

[The later two-field experiment](issued-packed-wallet.md) puts both sets of openings, their response arrays and early GKR rounds into the shared proof. The measurements below cover the original binary-leaf experiment.

The experimental packed backend reduced **32,411,264 bytes of signed proofs to a 25,335,156-byte packet** for 256 payments. The saving was **7,076,108 bytes (21.8%)**. A single 602,848-byte proof covers all 8,704 binary column openings. The packet is 5,334,012 bytes smaller than the [earlier aggregate](issued-native-h.md) on the same inputs.

The two measurements answer different questions. `private-leaves --packed-h` produces a standalone aggregate that a verifier can check with the ordered public payment statements and the agreed wallet program and group size. `packed-opening` measures one operation given an authenticated root and a claimed evaluation. A separate [projection for the entire verifier](#projection-for-the-entire-verifier) estimates the cost of also hiding the parts of the wallets still visible in the standalone aggregate.

## Complete packets

| Issued wallets | Input bytes | One shared proof | Complete packet | Net saving | Peak RSS (GB) |
|---:|---:|---:|---:|---:|---:|
| 1 | 126,828 | 276,480 | 373,332 | -194.4% | 2.24 |
| 32 | 4,056,128 | 481,024 | 3,577,300 | 11.8% | 3.01 |
| 256 | 32,411,264 | 602,848 | 25,335,156 | 21.8% | 7.88 |

Negative savings mean expansion. Each run uses independently issued signed V2 ROM wallets at seed 41. Smaller blocks are prefixes of the same ordered 256 inputs as the [native H benchmark](issued-native-h.md). All input proof digests and statement bytes matched. The packet and input sizes exclude the same public keys and payment IDs, 344,064 bytes at 256 wallets. A fresh process accepted each saved packet with only the external statements and public policy. [Timings, projected memory, peak RSS and file digests](issued-packed-h.csv) give individual runs.

Both backends replace 31,088 serialized bytes per wallet in these runs, including the binary nonces, field values and run controls. The 34 replacement digests leave 30,000 bytes of savings per wallet before framing and proving costs. In the 256-wallet case, the retained wallet sections and leaf digests are identical byte for byte. Both prove the same SHA-256 preimages, opening equations and subfield constraints. The packed version commits to the entire group's Boolean hash trace, folds across all the repeated leaf verifications and opens just one evaluation of the committed bits.

| Part of the 256-wallet packet | Native H bytes | Packed H bytes |
|---|---:|---:|
| Four response arrays | 9,732,096 | 9,732,096 |
| Odd-field nonces, values and run headers | 6,726,656 | 6,726,656 |
| Merkle paths in both fields | 4,074,112 | 4,074,112 |
| Seed, phase, GKR, evaluation sumchecks and seal | 3,919,872 | 3,919,872 |
| Leaf digests | 278,528 | 278,528 |
| Framing | 1,104 | 1,044 |
| Shared proof data | 5,936,800 | 602,848 |
| **Total** | **30,669,168** | **25,335,156** |

The two backends share the [packet parser and native wallet replay](../../lib/gordiehowe/folding/issued_wallet_h_block.h). The packed wire uses version 2 of `GHWHALL` and defaults to a single group. The verifier pins the group size. Version 1 uses the earlier native circuit. In either case the verifier derives the Merkle roots, query positions and affine coefficients from the public statements and the retained proofs. The odd opening, Merkle paths, four response arrays and earlier transcript are still in the packet. This leaves a floor of 24,732,308 bytes at 256 wallets and one group, even if the common proof were free.

**Proving time and RAM.** On an Apple M2 Pro with 32 GiB RAM, the packed run took **285.33 s to produce and 12.52 s to verify** the 256-wallet packet. The fresh verifier took 13.05 s. Native H took 27.51 s to produce and 12.68 s to verify. Production includes wallet replay and excludes issuance and one-time setup. Constructing the packed SHA template took 0.057 s. Compiling the earlier native shared circuit took 122.16 s. The packed run shared the machine with CTest, so these single-run timings are indicative.

The complete packet benchmarks used macOS arm64, Clang 21.1.8, Release, `GH_ROUND_TARGET=246` and `GH_THREADS=multi` with up to 12 threads. Issuance ran serially. Peak RSS covers the entire process including wallet preparation and compilation. For the 256-wallet run it reached **7.88 GB**, down from 20.51 GB for native H. The admission estimate for this packed group was 18.79 GB excluding compilation. The estimate budgets two packed tables, transform scratch, the folded values and weights, and the first full-width codeword and tree. It adds 25% and 8 GB of reserve, 4 GB for the reductions and template, 1 MB per wallet and 4 KiB per padded leaf.

These are research protocols for public issued proofs. The new sumchecks and packed openings are unmasked. The composed protocol has no Lean proof or concrete security bound. The existing fixed-height recursive switch results cover a narrower protocol.

## How the shared proof works

1. **Build one bit table.** The prover reuses the [sparse SHA circuit](../../lib/gordiehowe/folding/signed_wallet_h_leaf.h) for every binary opening. Each row contains the 960-byte column, its SHA intermediates, constants and padding to $2^{20}$ bits. The number of rows is the next power of two above or equal to $34B$ for a group of $B$ wallets. Padding repeats the last opening and its public data. The 256-wallet run uses 16,384 rows and a 2 GiB packed table.
2. **Reduce the leaf index.** After absorbing the public context and the table root, the [prover and verifier](../../lib/gordiehowe/folding/packed_wallet_h_proof.h) draw a multilinear random combination of the SHA gates, digest bits, two affine equations and subfield test. A second point selects the multilinear evaluation of the per-leaf residuals. At each leaf-index round the prover sends the two endpoint sums and a quadratic coefficient. The verifier checks the interpolation of the endpoints at the old coordinate, draws a fresh coordinate and evaluates the quadratic there. Products of two folded wires and products of a folded public coefficient with a folded wire both contribute to the quadratic term. Each worker rebuilds just two folded rows from the committed bits.
3. **Reduce the wire indices.** The result is a single quadratic form $V^T M V$ on the folded row. The two wire sumchecks first contract $MV$ and then the left evaluation weights against $M$. They traverse one shared wiring template. A virtual upper half supplies a public one at index zero and zeros elsewhere. This keeps the constant wires independent of prover-chosen bits.
4. **Open one bit evaluation.** After removing the public half, two evaluations of the same 20-variable multilinear polynomial remain. The restriction to their line has degree at most 20. The prover supplies both endpoints and 19 other evaluations before a random point on that line is chosen. The verifier then checks one [packed opening](../../lib/gordiehowe/folding/packed_bit_opening.h) at that point and the previously sampled leaf coordinates, against the original root.

For 256 wallets, the root takes 32 bytes, the 14 leaf rounds take 1,344 bytes, the two 21-round wire reductions take 2,688 bytes and the line takes 672 bytes. This adds 4,736 bytes to the bit opening. The model predicts 603,040 bytes total for this proof, including the expected Merkle siblings.

## Packing and streaming

Thirty-two Boolean values are the coordinates of a word $w$ in $\mathrm{GF}(2^{32})$ inside the 256-bit binary challenge field. Let $d_b$ be the trace-dual basis for bit $b$. Its value is $\operatorname{Tr}(d_b w)$. For an evaluation with low bit-selector coordinates $u$ and high word coordinates $z$, the prover opens

$$
m_i=\sum_y \operatorname{eq}(z^{2^{-i}},y)w_y,\qquad 0\leq i<32.
$$

The verifier reconstructs the claimed evaluation as
$\sum_i m_i^{2^i}\sum_b\operatorname{eq}(u,b)d_b^{2^i}$.
Two more forms check $M(r)^{2^{32}}=M(r^{2^{32}})$ for the word multilinear extension $M$ at an independent random point. All 34 values are absorbed before batching. The proof charges 1,088 bytes for them. Factoring each equality table across row bits and two pieces of the column index avoids storing 34 full vectors of weights.

The [first commitment](../../lib/gordiehowe/folding/streamed_word_commitment.h) puts the words in 128 rows. It uses the same polynomial basis as the embedded 32-bit field. The systematic row width is a power of two and the first code has eight cosets. The prover reads the first directly and computes each other coset by an inverse transform followed by a shifted forward transform. It hashes columns as four-byte little-endian entries in row order. A tile of at most 32,768 digests feeds the Merkle tree in order, keeping one pending subtree per level. After the first child is committed and the query positions are known, a second pass regenerates the queried columns and missing siblings. Only the first child and subsequent stages use 32-byte entries. The first child has expansion four and later stages use eight, with at most 4,096 terminal cells. The per-stage query schedule uses the existing $(3/5)^{178}$ missed-column target.

The single-threaded [opening-only benchmark](packed-openings.csv) checks this last operation separately on the length-prefixed wallet packets padded to a power of two. The target is computed directly from the original bits and checked against the packed opening. At 256 wallets the opening took 395,808 bytes, compared with 396,288 expected. This excludes the 32-byte root and 32-byte target. The benchmark harness issues and verifies the wallets to supply those values.

## Projection for the entire verifier

**The conditional projection is 1,744,928 bytes (18.61× compression) with peak RAM of 215.03 GB.** The [model](packed_wallet_model.py) uses the [signed V2 counters](signed-traces.csv) and the same explicit Boolean SHA and Keccak layout, public SHA checkpoints and packet controls as the earlier [14.04× calculation](switch_parameters.py). Its input baseline is 256 times the 126,828-byte fixture, or **32,467,968 bytes**. These are projected sizes. No aggregate of the full hidden verifier was generated.

| Budget item | Expected bytes | With maximum Merkle paths |
|---|---:|---:|
| Binary commitment and opening | 850,048 | 871,200 |
| Odd commitment and opening | 772,768 | 794,624 |
| GKR in both fields | 9,088 | 9,088 |
| Lengths, controls, two SHA checkpoints and cross-field counts | 27,648 | 27,648 |
| Extra switch messages reserved by the earlier model | 19,840 | 19,840 |
| Additional front-end allowance | 65,536 | 65,536 |
| **Total** | **1,744,928** | **1,787,936** |
| **Input / projected packet** | **18.61×** | **18.16×** |

The maximum-path column changes only the Merkle path counts for the fixed dimensions. A larger circuit, more messages or a different security budget could exceed both columns. [Stage dimensions and charges](packed-wallet-stages.csv) include the roots, opened columns, compressed authentication paths, two field elements per round and the final disclosures. Add the 34 binary and two odd-field measurements separately. The switch reserve keeps the earlier two out-of-domain elements per row and one extra field element per round in the budget.

**Source layout.** Boolean values account for 99.25% of the binary cells. The binary table packs 252,470,108,416 bits at 32 per word and represents 1,908,091,648 wallet-field values with four subfield coordinates each. This brings the binary source from 8.14 TB at 32 bytes per cell to 62.09 GB before padding. The odd table uses two Goldilocks limbs per wallet arithmetic value and one base element per packet bit. The latter choice lets the odd prover open individual packet bits without a second bit decomposition.

Including a zero cell in each table and rounding up gives $2^{34}$ binary words (68.72 GB) and $2^{31}$ odd words (17.18 GB). This leaves 1,657,811,703 spare binary words and 41,081,855 spare odd words. The odd side is particularly sensitive to extra wiring and padding.

**Additional work assumed.** The entire verifier would need to combine its GKR, interpolation and packet-binding claims before opening the tables. For a general bit coefficient $a_{yb}$ the coefficient in twisted form $i$ becomes $\sum_b d_b a_{yb}^{2^{-i}}$. Direct linear coefficients on the four arithmetic coordinates can go into form zero. This assumes the coefficients can be regenerated in bounded pieces. The implemented H prover handles a single bit evaluation after its line reduction. The later two-field experiment implements the odd commitment and its membership check. The fully hidden circuit still needs mixed forms and gate generation for the remaining native verifier arithmetic. Its packed wire and memory figures are conditional on these changes.

### Projected mining-server RAM

The admission rule adds 25% to the largest simultaneously live allocation set, then adds 8 GB of reserve. Peak projections above 256,000,000,000 bytes are rejected. These numbers exclude compilation. Each stage regenerates the needed data or releases it for the next stage. In particular, the binary root is computed first and retained while its tape is discarded. After the odd proof, the binary tape is rebuilt from the original issued proofs. Both roots precede the first challenge.

| Phase | GB before headroom | GB including headroom |
|---|---:|---:|
| binary commitment | 137.71 | 180.13 |
| binary GKR | 107.37 | 142.22 |
| binary opening replay | 165.62 | 215.03 |
| binary interpolation | 131.00 | 171.75 |
| binary recursive tail | 126.97 | 166.71 |
| odd commitment | 120.26 | 158.32 |
| odd GKR | 141.73 | 185.17 |
| odd source opening | 151.40 | 197.25 |
| odd recursive tail | 46.31 | 65.88 |

The largest phase simultaneously holds the 68.72 GB source, one 68.72 GB transform buffer, 0.27 GB of transform twiddles, up to 8.59 GB for two full-width child arrays and 19.33 GB for the child’s encoded table and tree. Source interpolation and later folds reuse the coset workspace. The model charges eight extra full-width source arrays during interpolation and bounds transform scratch at 16 workers. The odd branch uses a 32-row base-field source, expansion four, a stored commitment tree and one worker for the first transform. Across both fields, including recomputation of the first binary table, the schedule generates 1.20 TB of encoded values. This volume excludes intermediate memory traffic.

The GKR estimate assumes the prover can generate arithmetic gates and repeated hash templates in bounded pieces. A proposed implementation would keep at most $2^{29}$ 32-byte entries in each of two folded vectors and 4 GiB for generated wiring, equality factors and staging. Before the folded vectors fit, it can evaluate a requested entry from its aligned block of original slots and the already sampled coordinates, replaying blocks as necessary. Later rounds can fold in place. Equality weights can be regenerated by splitting the index and multiplying two smaller table entries. Time for this repeated computation remains unmeasured. The existing dense two-field prover still has its own admission check and cannot run this model at 256 wallets.

## Reproduction

Use the [Release build](native-performance.md#reproduction) from the repository root. The fixed seed reproduces benchmark inputs. The packed proof itself has no prover randomness. The first command saves a complete packet. The second checks it without issuing or reading any wallet proofs.

```sh
export GH_ROUND_TARGET=246 GH_THREADS=multi
bench=build/bench/aggregation_issued_bench
out=$(mktemp -d)
"$bench" private-leaves --profile v2 --packed-h --lanes 256 --seed 41 \
  --proof-out "$out/block.bin" --statements-out "$out/block.st"
"$bench" private-leaves --profile v2 --packed-h \
  --verify-in "$out/block.bin" --statements-in "$out/block.st"
wc -c "$out/block.bin" "$out/block.st"
```

Set `--batch-wallets` on both commands to use smaller groups. The same backend accepts `--wallet-list` and `--statements-in` with archived proofs as described in the [native H instructions](issued-native-h.md#reproduction). The following runs the isolated opening, the model, and the verifier tests.

```sh
GH_THREADS=single "$bench" packed-opening --profile v2 --lanes 256 --seed 41 \
  --proof-out "$out/opening.bin"
python3 analysis/aggregation/packed_wallet_model.py
python3 analysis/aggregation/packed_wallet_model.py --csv
python3 analysis/aggregation/packed_wallet_model_test.py
cmake --build build --target gordiehowe_folding_test -j2
ctest --test-dir build -R '^(StreamedWords\.|PackedBitOpening\.|PackedWalletH\.|GordieHoweIssuedBlock\.Packed)' \
  --output-on-failure
```
