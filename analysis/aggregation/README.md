# GordieHowe folding and payment-proof aggregation

**Standalone two-field aggregates.** [The new server experiment](issued-packed-wallet.md) checks both Merkle trees, all 83 columns, all four response arrays and their opening equations in shared proofs. The smaller mode also checks 308 early GKR round pairs and the SHA-256 and cSHAKE256 transcript that generates their challenges. The 32-wallet run compressed **4,056,128 bytes to 1,439,308 bytes (2.82×)** and a fresh process verified the result. On 256 wallets, the complete packets are projected at **4,398,476 bytes with early rounds** or **5,342,508 bytes without them**. The respective RAM projections are 118.19 GB and 67.90 GB. [Run the benchmark](run_packed_wallet.py) · [Measured packets](issued-packed-wallet.csv)

**Earlier binary-only aggregate.** With `--packed-h`, 256 independently issued signed V2 proofs went from **32,411,264 bytes to 25,335,156 bytes (21.8% smaller)**. One 602,848-byte proof covers all 8,704 binary column openings. Peak RSS was 7.88 GB against an 18.79 GB projection. On an M2 Pro with up to 12 threads, proving took 285.33 s and verification took 12.52 s during a concurrent test run. The packet still carries the wallet responses, earlier transcript, odd openings and Merkle paths. [Packed commitments and reproduction](issued-packed-h.md) · [Measurements](issued-packed-h.csv)

**Projection for the entire verifier.** Packing 32 Boolean cells into each binary subfield word and processing the code one coset at a time gives a conditional **1,744,928-byte packet (18.61× compression)** on the 32,467,968-byte representative input. Projected peak memory including headroom is **215.03 GB**, below the 256 GB limit excluding compilation. This calculation assumes streamed gate generation for the entire native verifier and mixed arithmetic and Boolean openings. The running experiment still discloses the challenges used to derive the circuit weights. [Assumptions and memory by phase](issued-packed-h.md#projection-for-the-entire-verifier) · [Per-stage sizes](packed-wallet-stages.csv) · [Model](packed_wallet_model.py)

**Earlier native H backend.** The experimental `--native-h` backend reduced 256 independently issued signed V2 wallet proofs from **32,411,264 bytes to a complete 30,669,168-byte packet (5.4% smaller)**. It puts all 34 binary openings per wallet into 16 shared proofs, each covering 16 wallets. The verifier uses the packet and ordered public statements. Projected prover memory was 60.48 GB and measured peak RSS was 20.51 GB. [Construction, scope and reproduction](issued-native-h.md) · [Measurements](issued-native-h.csv)

**Smaller groups.** With the same eight input proofs, hiding all 34 binary columns per wallet took 1,034,426 bytes. The earlier two-field `--compact-switch` profile hid one column per wallet and took 1,383,672 bytes. The eight inputs totaled 1,013,120 bytes. [Compact switch measurements and memory model](compact-switch.md) · [Packet and proof sizes](compact-switch.csv)

**Earlier full-circuit size model.** For 256 signed wallets totaling **32,467,968 representative input bytes**, the V2 classical ROM model gives **2,312,416 bytes (14.04× compression)** at fixed queries and **2,013,056 bytes (16.13×)** at minimum expansion eight. Both models charge explicit Boolean hashes, shared Merkle paths, run headers and 68.80 TiB of materialized codeword writes. Peak RAM and end-to-end runtime for a complete implementation remain open. The standalone four-edge construction took 15.06 s to prove and expanded its 256-wallet block by 0.50%. The article gives the wallet relation, prior work and separate ROM and QROM analyses. [December 11 article](folding-and-aggregation.pdf) · [Article source](folding-and-aggregation.tex) · [Parameter calculation](switch_parameters.py)

**Earlier 16-row profile.** On one M2 Pro core, the optimized V2 prover reduced the time to aggregate two archived wallets with one private column each from **3.44 s to 2.09 s**. Verification fell from **1.14 s to 0.51 s**. The standalone packet stayed at 768,028 bytes. For the four committed interpolation checks across 256 wallets, given authenticated trace roots, the same changes reduced proving from **10.84 s to 7.91 s** and verification from **2.22 s to 0.84 s**. With 12 threads available, proving took **2.94 s** for the same 894,752-byte interpolation proof. [Implementation, scope and reproduction](native-performance.md) · [Raw trials](native-performance.csv)

## Prior work on aggregating hash-based proofs

The closest measured proof-only baseline we found is the leanVM ML-DSA-44 experiment. Its 50 real leaf STARKs occupied 18,165,700 bytes. The root was 267,103 bytes, **68.01× smaller**. Summing the 63 merge timers in each run gives a median of **9.16 s** on an M4 Pro with eight requested threads. Including leaf generation gives 82.56 s. A comparison on the same payment relation must charge for wrapping each received GH proof in that system. [Per-node measurements](https://github.com/multivmlabs/leanvm-pq-signatures/tree/6e65409f5ba16dba633b5bddca5cc387b1e744d8/risc-v/results/trees/mldsa-100) · [Experiment and relation](https://ethresear.ch/t/exploring-post-quantum-signature-aggregation-for-eip-8288/26261)

DEEP commitments let a producer defer the children's FRI tests if it also receives a polynomial and commitment material from each child. An issued GH wallet exposes openings only at its original queries. STARKPack builds shared leaves across several witnesses before drawing those queries. FACS suggests a different experiment with unchanged wallets, since the GH block producer already knows the outer codewords. The final decider and its openings would have to be included in that comparison. [DEEP commitments](https://eprint.iacr.org/2024/1752) · [STARKPack](https://eprint.iacr.org/2024/661) · [FICS and FACS](https://eprint.iacr.org/2025/737)

BOIL batches Reed–Solomon proximity claims and checks the final accumulator once. Its Plonky2 prototype reports a 4 MB accumulator for a 270 MB witness at degree 2¹⁸. Both figures describe prover state. Applying BOIL directly to issued wallets would require the prover to retain encoded polynomial data. [BOIL, Sections 3 and 6](https://eprint.iacr.org/2024/1993)

## Earlier estimates

The [three-page report](gordiehowe-payment-aggregation.pdf) compares the public V1 draft with repository V2, distinguishes classical from quantum-oracle sizing, and prices smaller block proofs. Its V2 wallet proves the hash-only payment relation in 58,724 bytes. The issuer supplies a separate authorization signature. That placement gives the historical 256-payment projection of 14.93 MiB down to 1.45 MiB. [LaTeX source](gordiehowe-payment-aggregation.tex)

Putting ML-DSA-44 verification inside each wallet proof gives a measured 126,828-byte classical V2 wallet proof. The earlier 1.96 MiB and 21.95 core-seconds per payment projections used a 128-bit outer field. The revised separate-path projection is 2.60 MiB, and its end-to-end prover time remains unmeasured. [Inner-signature measurements and parameter correction](inner-signature.md)

At 256 private-nullifier updates per block, a model calibrated on one Apple M2 Pro core gives **about 4.0 core-seconds per payment for V1 and 2.78 for V2** to prove the specialized verifier relation. Literal verifier replay costs 8.17 and 2.95 respectively. Including a separately priced commitment pass for a compact proof gives planning figures of **5.05 and 3.89 core-seconds per payment**. The measured inputs are actual serialized GH proofs, verifier traces and proving kernels. These historical timings predate the implemented outer protocol and its wider fields. [Constructions for both versions](constructions.md) · [Measurements, equations and reproduction](measurements.md)

## Specification and implementation

On 256 SHA-256 compression blocks a Vega-style fold with an authenticated V2 opening reduced the proof from 74,198 to 65,348 bytes. Five single-core trials gave median prover times of 68 and 639 ms. For 32 independent Keccak permutations, retaining five column parities between paired rounds reduced 39,714 bytes to 35,570. The same change on a complete SLH-DSA-SHAKE-128s possession proof reduced 317,478 bytes to 253,846, with median proving time rising from 2.60 to 4.01 s. [SHA-256 fold and trials](https://github.com/cmlsharp/gordiehowe/blob/research/sha256-packed-fold/analysis/aggregation/sha256-packed-fold.md) · [Quartic checks and measurements](https://github.com/cmlsharp/gordiehowe/tree/research/hash-state-folding/analysis/hash-folding) · [SLH-DSA circuits and trials](https://github.com/cmlsharp/gordiehowe/tree/research/slh-quartic-checkpoints/lib/gordiehowe/examples/slh_dsa)

SHA3-256 shrinks the original signed V2 ROM wallet from 126,828 to 121,804 bytes. Quartic SHA3 with five intermediate parities gives 116,604 bytes. For two depth-32 paths, five parities give 115,900 bytes, within 64 bytes of the 115,836-byte wallet using one raw SHA-256 compression per parent. Full paired SHA3 gives 114,298 bytes at 1.18 seconds proving. Ordinary SHA3 gives 121,964 bytes in 101.5 ms and five parities take 106.8 ms, medians of five single-core trials. [Payment hash and node encodings](inner-signature.md#sha3-256-for-the-payment-id) · [Per-trial signed-payment results](https://github.com/cmlsharp/gordiehowe/blob/research/hash-state-folding/analysis/hash-folding/signed-payments.csv)

The [issued-wallet prototype](issued-merkle-benchmark.md) verifies a block of 256 actual signed wallets and moves four Merkle nodes per wallet into a common GH proof. At V2 ROM parameters its full packet expands 32,419,360 bytes to 32,582,538 bytes. One core took 15.06 s to produce the packet and 13.38 s to verify it. The [Lean splicing theorem](../../formal/GordieHowe/ProofSystem/Folding/MerklePathCut.lean) covers the Merkle relation.

The two-field C++ aggregate now proves selected SHA-256 paths from issued wallets. On eight signed wallets with two edges each, the common outer proof occupied 728,992 bytes and the complete packet occupied 1,741,908 bytes. The producer took 8.48 s and the verifier 1.31 s on one M2 Pro thread. The direct Boolean estimate for aggregating all 256 complete wallets is 3.08 MiB with separate paths or 2.43 MiB with expected sibling sharing. [Issued-wallet measurements](quadratic-issued-paths.csv) · [Lean outer knowledge and completeness](../../formal/GordieHowe/ProofSystem/Folding/AggregationVerified.lean)

The [protocol specification](folding-specification.pdf) gives the V1 and V2 lane relations, issued-proof statement, verifier maps and code-switch decider in the GH draft's notation. The [issued-wallet theorem](../../formal/GordieHowe/ProofSystem/Folding/IssuedWalletProof.lean) relates the existence of accepted wallet bytes to a fixed projected trace, conditional on a faithful encoding of the concrete verifier. The interactive projection, GKR reduction and recursive switch extract one decoded message satisfying the original quadratic verifier equations and every linear site in every lane. The classical cross-field check binds ordered variable-length packets through affine openings on both commitments. [Projected extraction](../../formal/GordieHowe/ProofSystem/Folding/ProjectedQuadratics.lean) · [Packet equality](../../formal/GordieHowe/ProofSystem/Folding/WalletBlockBytes.lean) Lean now checks completeness and knowledge extraction for the fixed 32-byte, 16-row protocol in both oracle models. The signed-wallet application still requires a full local circuit for its byte verifier. [LaTeX source](folding-specification.tex) · [Signed-wallet relation and V2 ROM estimates](v2-rom-payment-relation.pdf) · [SHA3-256 comparison](inner-signature.md#sha3-256-for-the-payment-id)

The [native folding components](../../lib/gordiehowe/folding/) include a finite witness prover front end, a shared-map circuit for committed inputs and outputs, a public reference verifier for typed RS endpoints, and a serialized terminal row opening. The terminal re-encodes a disclosed child on the parent domain and verifies a shared Merkle path. An [issued-proof test](../../lib/gordiehowe/tests/gordiehowe_issued_trace_test.cc) checks the RS endpoints from three independent native payment-proxy proofs under each version. Each signed wallet already proves its ML-DSA check. The native aggregate binds the Fiat–Shamir transcript and carries the claims through every switch. The full signed-wallet frontend still needs to express the remaining wallet verifier checks on those committed cells. [Signed wallet opening relation](../../formal/GordieHowe/ProofSystem/Folding/V2SignedOpeningPair.lean)

## Shared interpolation on issued signed wallets

On 256 independently issued V2 ROM wallets, replaying all four native interpolation sites across the block took **96.82 ms**. Checking the four shared maps took **31.51 ms** on one M2 Pro core, a **3.07×** speedup for this operation. Each half made two calls, `512 → 3584` in the odd field and `653 → 9795` in the binary field. All 20 repetitions agreed with the native verifier outputs, including every projected coordinate. Wallet issuance, the remaining verifier equations, Merkle work, and outer proof I/O fall outside these timings. [Five repetitions per site](issued-rs-256.csv)

The verifier runs the native encoder on symbolic inputs, then walks its linear operations backwards to apply the transposed map once per site. Each lane weight splits into two elements of the wallet field. Projecting there and lifting the two resulting sums per coordinate reduced the four-site median from 137.46 to 31.51 ms, including the adjoints. Computing the four adjoints took 6.29 ms. Lean proves that reversing a linear operation list supplies exactly the verifier’s coefficients. It also proves that the binary weight decomposition is unique and commutes with the lane sum. [Native encoder adjoint and projection](../../lib/gordiehowe/folding/wallet_interpolation.h) · [Adjoint theorem](../../formal/GordieHowe/ProofSystem/Folding/AggregateNativeTranspose.lean) · [Field projection theorem](../../formal/GordieHowe/ProofSystem/Folding/AggregateWalletProjection.lean)

On the same signed relation, V1 `narrow` ran 41 odd-field and 66 binary-field interpolation sites per wallet. The literal checks took 2,417.92 ms per 256 wallets. Sharing them took 758.79 ms including 130.68 ms for the adjoints. Switching to V2 brings the shared cost for this operation down by 24.1×. Times are medians of five block totals. [V1 measurements](issued-rs-v1-256.csv)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench rs \
  --profile v2 --lanes 256 --seed 41 --reps 5
```

### Proving the committed wallet interpolations

The public inputs for this experiment are the ordered wallet statements, packet digests and two independently derived trace roots. Ordinary verification of each issued packet supplies the root data. For each of four sites and each wallet, the outer proof asserts that the committed vector is the native systematic RS encoding of its first `k` cells. The Fiat–Shamir transcript binds the wallet order and the two-field program, and the verifier checks the supplied roots against the first proof messages. Authentication of those roots to the original wallets is performed in the benchmark harness. A complete compressed-payment proof also needs that binding inside its relation. [Native prover and verifier](../../lib/gordiehowe/folding/quadratic_aggregate.h) · [Signed-wallet driver](../../lib/gordiehowe/bench/hash_comparisons/issued_rs_bench.h)

At 256 wallets the two tables held 1,835,024 odd cells and 5,015,056 binary cells including padding. Disclosing 16 terminal cells per field gave a **1,089,824-byte proof**. The prover took **13.68 s** and verification took **3.64 s** on one M2 Pro core, medians of three repetitions at seed 41. Issuing and replaying the 256 wallets took 25.90 s separately, and deriving both public roots took 9.32 s. The process peaked at 6.99 GiB. The original wallets totaled 32,411,264 bytes. The payment compression ratio requires verifying the complete wallet relation. [Recorded proofs](issued-rs-proofs.csv)

Raising the public terminal disclosure cap to 4,096 cells per field shortened the same interpolation proof by **16.85%**, to **906,144 bytes**, with medians of **14.29 s** to prove and **3.82 s** to verify. Using sparse GKR terminal rows and base-field interpolation reduced those medians to **10.59 s** and **2.12 s**. The output matched all 906,144 saved bytes. Preparing the public roots took 7.56 s and the run peaked at 6.24 GiB. The two actual disclosures held 464 and 1,232 cells. One Zstandard frame at level 19 reduced this proof to 859,025 bytes. With the same cap, proving the two-wallet V1 interpolation relation took 3.39 s and 729,696 bytes, compared with 89 ms and 360,384 bytes for V2. Applying the cap to the two-edge SHA experiment at eight wallets reduced the outer proof from 728,992 to 545,632 bytes. [Interpolation runs](issued-rs-proofs.csv) · [SHA runs](quadratic-issued-paths-terminal.csv)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench rs \
  --profile v2 --lanes 256 --seed 41 --reps 3 --prove-endpoints --terminal-cells 4096
```

### Reading SHA siblings from the committed wallet

In 256 independently issued V2 wallets, publishing the original column-run lengths and Merkle sibling counts cost 8,192 bytes. Publishing each packet's u64 length cost another 2,048 bytes. These values let the verifier compute the offset of every sibling and constrain the original control words on the same tape. With this 10,240-byte overhead, the 4,096-cell terminal scenario projects **2,370,688 bytes (13.70×)** with explicit Boolean hashes or **1,929,216 bytes (16.83×)** with packed hashes. These ratios use the article's representative input of 256 × 126,828 bytes. The actual 256-wallet header experiment consumed 32,411,264 bytes. [Reproduce the estimate](switch_parameters.py) · [Layout measurements](issued-packet-layout.csv)

For one 126,828-byte wallet, the proof of its two committed bit copies, framing, and public run words occupied 822,624 bytes. Merging like monomials after each pair of GKR variable bindings reduced median proving time from 13.52 s to **5.99 s**. The saved proofs were byte-for-byte identical. Sparse terminal rows and base-field interpolation brought the same framing proof to **3.64 s**. Adding two tagged SHA-256 edges from the wallet's native H opening produced **829,600 bytes in 4.54 s**, with **1.03 s** verification and **2.22 s** to prepare the program, assignment and independent roots. The SHA inputs reference the original sibling bytes directly. The caller supplies both roots and the path endpoints derived by wallet replay. Two wallets with four edges produced 868,896 bytes in 13.69 s, in one run. The eight-wallet hybrid with all surviving checks verified by native GH also improved from 9.07 s to **3.62 s** at the same 1,558,548 packet bytes. [Packet benchmark](issued-packet-layout.csv) · [Hybrid measurements](quadratic-issued-paths-terminal.csv) · [Lean slot substitution](../../formal/GordieHowe/ProofSystem/Folding/AggregateNativeSHAPacket.lean)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench layout \
  --profile v2 --lanes 1 --seed 41 --path-depth 2 --prove
python3 analysis/aggregation/switch_parameters.py --public-run-layout --hash-layout bit-dag --terminal-sweep
```

### Decoding and checking an issued wallet on both field tapes

All 2,330 systematic response elements and 3,306 sent column values come directly from the original committed bytes. The decoder enforces the native column runs, the 128 phase range quotients and canonical Goldilocks limbs. Each of the four codewords agrees with an independent native replay at every evaluation point. The optional opening checks evaluate all 19 sumcheck rounds and the two endpoints against these same responses. [Circuit](../../lib/gordiehowe/folding/signed_wallet_controls.h) · [Lean sumcheck](../../formal/GordieHowe/ProofSystem/Folding/V2OpeningSumcheckPart.lean)

| Checks on one signed V2 wallet | Outer proof | Prove | Verify |
|---|---:|---:|---:|
| Four interpolations on the framed wallet | 826,528 B | 4.33 s | 0.95 s |
| Full decoder and four interpolations | 828,416 B | 4.70 s | 1.03 s |
| Decoder, interpolations and 19 opening rounds | 829,472 B | 4.75 s | 1.04 s |
| Above, plus 166 reconstructed entries and two batching keys | 827,328 B | 4.73 s | 1.04 s |

Times are medians of three runs on one M2 Pro core at seed 41 with a 4,096-cell terminal. The proof byte counts exclude public inputs. The opening rounds use 784 bytes per wallet of challenge and target ports from accepted native replay. With the reconstructed columns, the verifier also receives 1,740 bytes of weights, indices and batch seed data, and 2,656 bytes of output claims. Two 32-byte keys and the committed wallet seed reproduce all 35,328 native batching bytes. Preparing the full component program, witness and roots took 2.19 s. With two wallets it produced 849,632 bytes in 9.03 s and verified in 2.05 s. [Decoder measurements](issued-packet-field-checks.csv) · [Opening measurements](issued-packet-openings.csv)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench layout \
  --profile v2 --lanes 1 --seed 41 --batch-seeds --prove --check-binding
```

The verifier can also derive the keys from bytes bound to the wallet itself. With `--batch-prefix roots`, it receives the wallet seed, the two domain roots and the H key (128 bytes per wallet). It computes the A key from the statement and these roots. With `--batch-prefix response`, it receives the seed, both roots and the original 529-element A response (8,560 bytes), and computes both keys. The one-wallet proof with both keys derived was 828,992 bytes, with median proving and verification times of 4.69 s and 1.04 s. For two wallets it was 850,208 bytes, with times of 8.85 s and 2.03 s. Both modes still use the opening challenge and target ports above. [Physical prefix circuit](../../lib/gordiehowe/folding/signed_wallet_batch_prefix.h) · [Measurements](issued-batch-prefixes.csv)

With `--h-leaves 1`, the circuit hashes one complete original binary-field opening. The native SHA-256 message consists of the leaf tag, a 64-byte private nonce, and 56 full 16-byte field encodings. The first two values come from the reconstruction equations and the other 54 come from the packet decoder. The 961-byte message takes 16 SHA blocks and 776,966 quadratic gates. Its 32-byte public digest replaces the two public field claims. The component proof was 837,024 bytes, with median times of 6.29 s to prove and 1.41 s to verify. Including two Merkle edges from that same leaf produced 836,928 bytes. The native test exports the physical gate rows, input bits and output wires for independent Lean replay. [Leaf circuit](../../lib/gordiehowe/folding/signed_wallet_h_leaf.h) · [Raw measurements](issued-binary-leaves.csv)

With `--public-trees`, the verifier receives both original Merkle roots and the two packet tails starting at the first nonce. It expands canonical short field encodings, hashes all 83 queried leaves and checks both native multiproofs. The outer circuit binds the disclosed bytes to the original packet and checks both omitted values per column. The one-wallet experiment added 73,564 public bytes. With 256 wallets, the verifier authenticated 21,248 leaves against 512 roots in 78.92 ms on one core (median of five). Those wallets occupied 32,411,264 bytes; the roots and tails occupied 18,775,680 bytes. The standalone check also uses 679,936 bytes of reconstructed entries and 84,992 bytes of query positions. This disclosure option has different bandwidth costs from the compact circuit projection. [Aggregate measurements](issued-complete-openings.csv) · [Public replay timings](issued-public-tree-replay.csv)

### Standalone aggregate with private wallet openings

`private-leaves` removes the nonce and sent values of the first requested H columns from each original wallet. From the remaining bytes, the verifier constructs a canonical placeholder column and replays both native reductions, the opening challenges and the seal. Columns at other queries depend only on their own values and the shared public responses. The outer proof supplies the true digests at the private queries, and the verifier checks both original Merkle roots. The verifier reads the aggregate and the ordered public keys and payment IDs. The wire includes every additional digest, length, run header and outer proof byte. [Packet implementation](../../lib/gordiehowe/folding/issued_signed_wallet_aggregate.h)

For one private leaf, the complete packet grew from 126,828 to 963,290 bytes. It removed 914 original bytes and carried a 32-byte leaf digest and an 837,280-byte outer proof. Proving took 6.68 s and verification 1.82 s on one M2 Pro core, the medians of three runs. A second process verified the saved packet in 1.98 s. For two wallets, each with one private leaf, 252,504 input bytes produced 1,130,172 bytes in 13.87 s and verified in 3.73 s. [Wire measurements](issued-standalone-leaves.csv)

With `--leaf-only`, the circuit checks the 54 private sent words against their run types and applies two affine corrections to the public placeholder column. It hashes the reconstructed native leaf. This brings the one-wallet outer proof to 483,008 bytes and the complete packet to **609,018 bytes**. Median one-core times were **1.74 s to prove and 0.59 s to verify**, with 0.63 s for a fresh process to verify the file. The two-wallet run took 3.55 s and 1.19 s for 779,836 bytes. Timings exclude wallet issuance and verification-key compilation. Both modes authenticate the same wallet relation. [Circuit](../../lib/gordiehowe/folding/signed_wallet_private_leaf_block.h) · [Affine reconstruction theorem](../../formal/GordieHowe/ProofSystem/Folding/V2OpeningMixedDelta.lean) · [Terminal sweep and wire measurements](issued-standalone-leaves.csv)

For wallets received from other processes, `--wallet-list` takes one raw proof path per line, resolved relative to the list. `--statements-in` supplies the corresponding 1,312-byte verification key and 32-byte payment ID for each wallet in order. The producer compiles the public verifier shape without generating a key or signature. The following fixed-query run accepts two independently issued payments. A fresh verifier needs only the block and statements.

```sh
export GH_THREADS=single GH_ROUND_TARGET=246
fixtures="$PWD/analysis/fixtures"
printf '%s\n' "$fixtures/signed-v2-seed41.proof" "$fixtures/signed-v2-lane1-issued.proof" > wallets.txt
cat "$fixtures/signed-v2-seed41.statement" "$fixtures/signed-v2-lane1-issued.statement" > payments.bin
build/bench/aggregation_issued_bench private-leaves --profile v2 --leaf-only \
  --omit-terminal-coordinate --wallet-list wallets.txt --statements-in payments.bin --proof-out block.bin
build/bench/aggregation_issued_bench private-leaves --profile v2 --leaf-only \
  --omit-terminal-coordinate --verify-in block.bin --statements-in payments.bin --program-out program.bin
```

The two archived inputs totaled **253,784 bytes** and produced a **768,028-byte block**. Proving took 3.781 s, verification 1.252 s, and a fresh process verified the saved file in 1.328 s. Reversing the statements caused both producer and verifier to reject. With the first wallet alone and `--rate-denominator 8`, 126,828 input bytes produced 531,578 bytes in 1.815 s and verified in 0.595 s. Times are three-run medians on one Apple M2 Pro core with Clang 21.1.8 Release, excluding one-time compilation. The fresh-process times are single runs. [Per-trial data](issued-file-replay.csv) · [First wallet](../fixtures/signed-v2-seed41.proof) · [Second wallet](../fixtures/signed-v2-lane1-issued.proof)

For 256 wallets, hiding all 34 binary columns per wallet still sends 24,744,600 bytes for a 32,411,264-byte input, including framing and replacement digests. The best possible compression with these public fields is **1.31×** even with a free outer proof. Removing both domains’ entire opening tails for free would leave 53,328 bytes per wallet (2.37×). Removing the four native response arrays as well would leave 15,312 bytes per wallet (8.27×). Reaching 10× requires compressing some of the surviving transcript. Run `aggregation_issued_bench openings --profile v2 --lanes 256 --seed 41 --reps 1` to reproduce the disclosure counts. [Exact public byte counts](issued-private-leaf-floor.csv) · [Native layout](../../lib/gordiehowe/folding/signed_wallet_layout.h)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench private-leaves \
  --profile v2 --lanes 1 --h-leaves 1 --leaf-only --seed 41 --proof-out block.bin --statements-out payments.bin
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench private-leaves \
  --profile v2 --lanes 1 --h-leaves 1 --leaf-only --verify-in block.bin --statements-in payments.bin \
  --leaf-rows-out control.rows --program-out program.bin
```

The standalone `--check-binding` run writes the private nonce and canonical field words back into the surrogate packet, checks byte equality with the issued wallet, and runs its ordinary verifier. The fresh verifier can export any private column's two affine equations, 56 word bindings and 54 subfield guards. Use `--leaf-rows-index 1 --leaf-rows-out second.rows` for the second selected column in wallet and query order. The default index is zero. The first column's export matched the producer's seed-41 fixture byte for byte under both query schedules. Run `python3 analysis/aggregation/check_signed_private_leaf_rows.py control.rows` to check the coefficients. [Seed-41 fixture](../fixtures/signed-v2-seed41.private-leaf-rows.gz) · [Field equations in Lean](../../formal/GordieHowe/ProofSystem/Folding/V2SignedPrivateOuter.lean)

To check a multi-column program, repeat `--controls` once per selected column when running the full-program checker. It derives every nonce, source byte offset, run flag, digest location and field-value slot in wallet order. On the two archived wallets it matched all **1,569,004 binary equations, 6,103,846 ordered corners and both leaf digests** in the pinned program. [Full-program checker](check_signed_private_program.py) · [Checked column layout](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnLayoutReplay.lean) · [Ordered block theorem](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnCheckedBlock.lean)

The Lean row reader matched all 112 rows for both archived wallets and for the second query of the first wallet. Changing a coefficient in the second wallet's first affine row caused rejection. From `formal/`, run `GH_ROW_FILE=/absolute/path/to/second.rows GH_FULL_ROWS=1 lake env lean ../analysis/aggregation/check_signed_private_rows.lean`. Set `GH_STRICT_SEED41=1` to check the original one-wallet fixture's absolute addresses. Full-width placeholders use the polynomial-basis element represented by byte `0x02`. [Executable Lean check](check_signed_private_rows.lean)

A fresh verification run with `--program-out program.bin` exports both complete field programs and prints the SHA-256 digest to which the verifier bound them. On the seed-41 fixed and expansion-eight circuits, the following differential matched **all 784,502 binary source equations and 3,051,918 ordered corners**, both implicit nonce layouts, and the actual public leaf digest. It detected a change to corner 1,000,000 even after the file digest was recomputed. The normalized SHA trace can be generated from the folding tests. [Full-program checker](check_signed_private_program.py) · [Reindexed SHA theorem](../../formal/GordieHowe/ProofSystem/Folding/AggregateNativeSHALeafBound.lean)

```sh
GH_AGGREGATE_LEAF_TRACE_OUT="$PWD/leaf.trace" ctest --test-dir build -R '^AggregateNativeTrace.CompleteBinaryWalletLeaf$'
python3 analysis/aggregation/check_signed_private_program.py --program program.bin \
  --pin 4d92bc988560f610c989f957599cb98abd0f121e824645c9cb57236e9e222230 \
  --sha-trace leaf.trace --packet block.bin --controls control.rows
(cd formal && lake env lean --run ../analysis/aggregation/check_signed_private_program.lean \
  ../program.bin ../control.rows ../leaf.trace ../block.bin)
```

The pin above applies to the fixed-query example. Adding `--rate-denominator 8` at issuance and verification changes the pin to `329d6d232a6d20a88f93e5a2af0eb98ee7aab1bd7ac891b0bb614a512477520b`. Use an absolute path for the trace when running CTest from a separate build directory. The independent Lean reader checked all 3,051,918 ordered corners and all 256 digest pins against each saved aggregate. It also accepted the expansion-eight export using only the verifier's reconstructed control rows. The raw-to-field lemma identifies each canonical 32-byte coefficient with its typed corner. [Lean byte reader](check_signed_private_program.lean) · [Raw-to-field lemma](../../formal/GordieHowe/ProofSystem/Folding/V2SignedPrivateRawBridge.lean)

Lean constructs a strictly parseable wallet from the public sections and the extracted nonce and field words. For each reconstructed wallet it proves that the arithmetic and binary reductions return the same targets and coefficient functions as the public replay. The binary verifier samples the same transcript challenges and query indices from its reconstructed section. The source-equation theorem identifies the selected public leaf digest with SHA-256 of the reconstructed 961-byte message, given the matching program fragments and metadata. [Ordered private-column block theorem](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnBlock.lean) · [Arithmetic reduction](../../formal/GordieHoweCerts/Applications/SignedPayment/FreshAReduction.lean) · [Binary reduction](../../formal/GordieHoweCerts/Applications/SignedPayment/FreshHReduction.lean) · [Source equations and SHA binding](../../formal/GordieHowe/ProofSystem/Folding/V2SignedPrivateSourceEmbed.lean)

For both the fixed 178-query and public variable-query protocols, the ROM extractor outputs an ordered tuple of wallet bytes accepted by the signed-payment verifier. The QROM theorem gives online extraction for the same relation with its quantum loss. The remaining certificate inputs concern public replay, Merkle paths, physical source rows and their public coefficients. All private payload cells, inverse witnesses and nonce bits come from the decoded assignment. The full compact circuit in the 256-payment projection still requires its own certificate. [Fixed-query extraction](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnKnowledge.lean) · [Variable-query extraction](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnVariableKnowledge.lean) · [Physical byte decoder](../../formal/GordieHowe/ProofSystem/Folding/V2SignedPrivatePinDecode.lean)

The standalone envelope reader binds each recovered wallet to its consecutive 1,344-byte statement in the external file. It reads the claimed leaf digests, reconstructs the public placeholder packet, and passes the exact suffix after the four-byte length to the outer verifier. The variable-rate theorem checks the public rate, terminal cap and exact per-stage query counts before applying signed-wallet recovery. The knowledge experiment fixes the circuit, its pin and public context before oracle queries. [Fixed-rate reader](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnWire.lean) · [Variable-rate file and extraction](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnVariableWire.lean)

Lean parses the outer roots, all 256 counters and the first GKR field messages. For a switch opening it proves that the descending active-node pairing consumes the formal verifier’s sibling list in order. The signed binary terminal-row certificate identifies all 524,288 physical GKR input ports and their pad coordinates. [Header and GKR encoding](../../formal/GordieHowe/ProofSystem/Folding/AggregationWireHead.lean) · [Merkle opening reader and sibling order](../../formal/GordieHowe/ProofSystem/Folding/AggregationWireSwitchOpening.lean) · [Signed binary input ports](../../formal/GordieHoweCerts/Applications/SignedPayment/HSourcePorts.lean)

The independent reader discovers the end of the wallet data from the received run controls, reproduces the SHA-256 and cSHAKE256 challenges, authenticates the sampled columns and checks terminal Reed–Solomon evaluations. With `--check-algebra` it also verifies both source GKR reductions, the shared bit counts and every accumulated switch target. It checks the arithmetic backwards from the disclosed child using the public program pinned by a fresh verifier. The short one-wallet proof at expansion eight passed across 405,568 outer bytes, 85 challenge draws and 271 terminal equations. The fixed two-wallet proof passed across 515,904 bytes, 95 draws and 356 terminal equations. Use the program pin printed by the verifier for the same block. [Transcript and envelope reader](check_signed_private_outer.py) · [Arithmetic verifier](check_outer_algebra.py) · [Terminal interpolation](check_switch_terminal.py)

```sh
python3 analysis/aggregation/check_signed_private_outer.py \
  program.bin "$program_pin" block.bin payments.bin --check-algebra
```

With `--convert-out short.bin` the reader converts both terminal openings to fifteen canonical elements per column. Running it on the short file restores the original packet byte for byte. The verifier reconstructs the sixteenth element from the disclosed child and authenticates all sixteen under the original root. Lean proves that for any short input, fixed challenges and child evaluations, this check accepts exactly when the corresponding full opening authenticates and passes its terminal equations. [Short byte reader and equivalence theorem](../../formal/GordieHowe/ProofSystem/Folding/SwitchTerminalWireCodec.lean) · [Reconstruction and uniqueness](../../formal/GordieHowe/ProofSystem/Folding/SwitchTerminalOmission.lean) · [Concrete stage and row order](../../formal/GordieHowe/ProofSystem/Folding/AggregationWireSwitchStage.lean)

Lean connects the short opening to its actual four stage challenges and to interpolation of the disclosed child on the parent grid. A second theorem derives ordered signed-wallet acceptance from the public surrogate checks and physical certificates for selected private columns. Those certificates compare raw SHA rows and parsed affine metadata against the loaded wallet. A fully disclosed reference proves that pinning each observed cell on both honest traces recovers exactly the original signed-wallet verifier. The full compact circuit and the equivalence of the complete native wire verifier to the typed protocol remain open. [Stage handoff](../../formal/GordieHowe/ProofSystem/Folding/SwitchTerminalStageHandoff.lean) · [Surrogate replay](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnPublicReplay.lean) · [Physical rows](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnPinReplay.lean) · [Disclosed reference](../../formal/GordieHowe/ProofSystem/Folding/IssuedPublicReplayPart.lean)

For the private-column construction, Lean builds the per-wallet certificate consumed by both query schedules from public replay and checks on the serialized binary source section. The public inputs identify the lane, selected query, wallet byte offset, nonce bit slots, raw SHA gate rows and 256 digest pins. The extracted private assignment then recovers accepted signed wallets in order. [Certificate and recovery theorem](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnCheckedBlock.lean)

For the fully disclosed reference, Lean instantiates both local circuits in the signed-payment ROM and QROM knowledge theorems. The records and their distinct table addresses are fixed before the adversary makes oracle queries. The classical extractor recovers accepted wallet bytes in statement order. The quantum theorem retains the compressed-oracle loss. Disclosing all those records has its own bandwidth cost. [Concrete ROM and QROM instantiations](../../formal/GordieHoweCerts/Applications/SignedPayment/DisclosedRelease.lean)

Native `private-leaves` issuance and verification select the short encoding with `--omit-terminal-coordinate`. The fixed one-wallet file moves from 609,018 to 597,626 bytes and the expansion-eight file from 540,250 to 531,578. The two-wallet fixed file moves from 779,836 to 768,444 bytes. The `rs --prove-endpoints` benchmark and `switch_parameters.py` accept the same option. [256-wallet timing trials](issued-rs-proofs.csv)

The Lean context checker discovers each wallet’s run lengths and sibling counts from the received bytes, reconstructs the public packet, and checks its run controls at their native offsets. Use the two hexadecimal values from the verifier’s `--print-context` output. Its last three arguments select a public query schedule, a number of private columns per wallet and a terminal size. The defaults are `0 1 4096`. [Executable context check](check_signed_private_context.lean) · [Public layout discovery](../../formal/GordieHowe/ProofSystem/Folding/V2SignedPrivateEnvelopeDiscover.lean)

On the saved two-payment block the independent reader matched all 250,840 disclosed bytes, 2,688 external statement bytes and the 528,992-byte outer payload. Swapping the two external statements changed the wallet pin. Changing a native run control or selecting the wrong public rate caused the reader to reject the envelope.

```sh
(cd formal && lake env lean --run ../analysis/aggregation/check_signed_private_context.lean \
  ../block.bin ../payments.bin "$wallet_pin" "$context" 8 1 4096)
```

### Moving public zero blocks out of the outer circuit

The two signed V2 GKR preambles contain 4,266 and 1,061 complete SHA-256 blocks of zeros. The block producer discloses their two incoming chaining states. The verifier computes the outgoing states, while the surrounding circuit must bind each private prefix and continuation to these boundaries. For 256 independently issued wallets, 16,384 bytes covered **1,363,712 SHA-256 compressions**. Replaying the public blocks and FIPS closing bytes took **33.40 ms on one M2 Pro core**, the median of five runs. All 512 challenge digests matched ordinary wallet verification. [Native benchmark](../../lib/gordiehowe/bench/hash_comparisons/signed_padding_bench.h) · [Raw measurements](issued-public-padding.csv)

With both states and the public parsing data charged, the explicit-Boolean V2 ROM projection becomes **2,323,808 bytes (13.97×)**. The modeled encoded writes fall from 137.07 to **68.80 TiB**. These figures describe the complete circuit model. The measured 33.40 ms covers only the verifier's public SHA continuations. [Wire model](switch_parameters.py)

### Proof size versus prover work

For a 10× target, minimum expansion two with fifteen entries per terminal column gives a **2,991,520-byte projected aggregate (10.85×)** with 17.20 TiB of writes. At 100 GiB/s this costs 2.94 minutes for writes alone. A 30-second producer would need about 587 GiB/s before paying for field operations and hashing. [Explicit-Boolean schedules](issued-rate-model.csv)

Passing `--rate-denominator 8` to both `private-leaves` commands selects a public query budget at minimum expansion 8. On the one-wallet fixture, the complete file fell from 609,018 to **540,250 bytes** in 1.75 s of proving and 0.57 s of verification. Minimum expansion 16 took 2.31 s to save a further 224 bytes. Minimum expansion 4 produced 555,386 bytes in 1.49 s. Times are medians of three single-core runs. The raw data include fresh-process verification. [Complete files and timings](issued-standalone-rates.csv)

The public schedule opens the smallest number of distinct columns giving at most the fixed profile's per-stage missed-column probability, `(3/5)^178`, under unique decoding. With the shorter terminal columns, minimum expansion eight gives 2,013,056 bytes (16.13×) at 68.80 TiB of modeled writes. Sixteen gives 1,940,608 bytes (16.73×) at 137.60 TiB. Thirty-two saves another 4,768 bytes and doubles the writes again. Run `python3 analysis/aggregation/switch_parameters.py --profile v2 --hash-layout bit-dag --public-run-layout --public-zero-runs --rate-sweep --terminal-sweep --omit-terminal-coordinate` to reproduce the variable-rate projections and the fixed-query 4,096-cell result. [Both terminal widths](issued-rate-model.csv) · [Calculation](switch_parameters.py)

Lean verifies the exact missed-column bound and charges the adaptive fold error. For the two-field aggregate it checks the public query counts, native sparse read positions and a verifier-query budget based on both schedules. The classical theorem gives extraction in the ROM. The quantum theorem bounds online extraction loss for the same 32-byte digest. The signed private-column specialization recovers the ordered accepted wallets under the public replay, Merkle and source-row conditions. [Classical extraction](../../formal/GordieHowe/ProofSystem/Folding/AggregationVariablePairBudget.lean) · [Quantum extraction](../../formal/GordieHowe/ProofSystem/Folding/AggregationVariablePairQROM.lean) · [Signed-wallet specialization](../../formal/GordieHoweCerts/Applications/SignedPayment/PrivateColumnVariableKnowledge.lean)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_issued_bench padding \
  --profile v2 --lanes 256 --reps 5 --seed 41
python3 analysis/aggregation/switch_parameters.py --public-run-layout --public-zero-runs \
  --hash-layout bit-dag --terminal-sweep
```

## Fresh-witness measurements

Four independent 150-compression SHA-256 preimages gave one **106,726-byte V2 proof** in **156.17 ms** to prove and **30.25 ms** to verify, on one M2 Pro thread. V1 gave **229,968 bytes**, **146.61 ms** and **40.71 ms**. These are warm medians for fresh witnesses. The V2 compiler merged 218,400 quadratic instances into a single zerocheck. [Raw timings](fresh-fold.csv)

```sh
cmake --build build --target gordiehowe_folding_test aggregation_projection_test aggregation_hash_bench -j 2
ctest --test-dir build -R 'GordieHoweFolding|AggregationProjection' --output-on-failure
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_hash_bench bench --profile v2 --blocks 150 --lanes 4 --reps 5 --seed 41 --params
```

## What the payment estimate covers

The linked draft’s 150 SHA-256 compressions, 130 KiB proof and 70 ms wallet prover estimate describe a single private-nullifier update. Its block producer receives that proof plus a separate account authorization. The aggregate covers both. The producer can use the public mempool transcript to prove all verifier executions without learning account secrets. We price one homogeneous update per transaction, one ML-DSA-44 signature, public verification keys and a public 32-byte transaction ID signed under the ledger’s context. A real deployment must specify that encoding. §8 provides no fixed batch size. [Kukreti, Gupta, Kaptchuk and Miers, Fig. 2 and §8, December 6 draft](https://www.cs.umd.edu/~imiers/pdf/pq_zcash_zexe.pdf)

### Measured size and work of one input proof

The calibration circuit really proves a SHA-256 preimage with 150 padded compression blocks. A sequential chain approximates the number of hash gates. The actual update additionally contains Merkle directions, encodings, membership and balance constraints. The table uses seed 41. Each verifier accepts the same proof bytes with and without the counters. Hash counts include leaf and internal hashes, transcript absorption and padding. Keccak counts include transcript-dependent cSHAKE squeezes.

| Input profile | Proof KiB | Native prove / verify, ms | SHA compressions | Keccak-f | Binary field products and MACs | Products inside RS maps | RS maps |
|---|---:|---:|---:|---:|---:|---:|---:|
| V1 `narrow` | 128.0 | 41.8 / 11.5 | 2,903 | 151 | 3,681,854 | 2,743,554 | 60 |
| V2 `v2` | 57.3 | 42.5 / 7.1 | 1,556 | 297 | 1,101,812 | 112,640 | 2 |
| V1 `wide` | 308.6 | 90.1 / 32.8 | 3,310 | 269 | 2,666,429 | 1,704,756 | 34 |
| V2 `v2q` | 123.7 | 79.9 / 22.5 | 1,566 | 307 | 1,068,417 | 102,400 | 2 |

The narrow columns use SHA-256 and GF(2¹²⁸). The wide columns use SHA-384 and GF(2²⁵⁶). V1’s per-round targets are 113.5 and 236 bits. V2 uses explicit application targets of 123 and 251 bits. Wide-profile results price the stronger inner parameters. Lean gives a separate QROM knowledge theorem for the fixed 32-byte outer protocol. The numerical security of the proposed 48-byte aggregate profile still requires instantiation. [QROM theorem](../../formal/GordieHowe/ProofSystem/Folding/V2IssuedQROM.lean) · [Profile definitions](../../lib/params/param_sets.h) · [Three seeds of operation counts](traces.csv)

## Producer cost

The baseline runs the original verifier once per transaction inside a single outer proof. The specialized construction groups identical RS interpolation maps across lanes, binds all their inputs and outputs, then proves a single interpolation per call site on a random linear combination. All original signatures, transcript hashes, query indices and Merkle paths still have to check. At batch 256, this substitution removes about 2.17 million priced field products per V1 narrow payment and 89 thousand per V2 payment. A generic recursive compiler that recognizes and shares these same linear maps can recover the saving. If fixed-coefficient RS operations cost only 20% of an independent full-field product, the best of the two modeled classical designs costs **3.95 s/tx for V1 and 2.78 for V2**. The modeled advantage of this specialization then disappears.

| Input and outer profile | Literal s/tx | Specialized s/tx | Sensitivity s/tx | Specialized core-s for 64 / 256 / 1,024 tx | With compact pass s/tx at 256 |
|---|---:|---:|---:|---:|---:|
| V1 `narrow` | 8.17 | 3.99 | 2.77–6.08 | 260 / 1,023 / 4,075 | 5.05 |
| V2 `v2` | 2.95 | 2.78 | 2.21–3.39 | 178 / 711 / 2,844 | 3.89 |
| V1 `wide` | 16.47 | 11.26 | 7.59–19.11 | 726 / 2,883 / 11,514 | 13.25 |
| V2 `v2q` | 9.01 | 8.58 | 6.39–12.38 | 549 / 2,196 / 8,783 | 11.71 |

The central scenario prices each RS endpoint as one full-field product, SHA-384 at 2.5 SHA-256 block equivalents, and allows 25% for trace wiring and decoding. The sensitivity columns vary all three assumptions together. These are scenario ranges. The compact-pass column adds the estimated time to encode and commit the proposed outer streams at each profile’s measured GH commitment throughput. The sum intentionally charges some commitment work twice. Different encoders, memory traffic, fixed-coefficient optimization and the final circuit layout can move the result outside these ranges.

The ML-DSA proving proxy contributes 31–83 ms per payment before the 25% allowance. The proxy uses decoded signatures and a private 32-byte message. An aggregator must bind the exact signed bytes, public key and strict signature decoding. If the ledger signs the entire raw proof as additional message bytes, the central specialized estimates rise to **4.97, 3.21, 15.71 and 10.31 s/tx**, respectively, before the compact pass. The block retains the public transaction bodies, nullifiers and any keys required for availability. The specialized prover does not create the wallet proofs again. [Authorization circuit](../../lib/gordiehowe/examples/mldsa/mldsa_emulated.h) · [Cost model](estimate.py)

## Bandwidth and final verification

At 256 transactions the inputs below include each payment proof and its 2,420-byte signature. Keeping the 1,312-byte public keys adds 0.32 MiB to both sides. The compact column models two unmasked code streams with a 16-row fold per stage, full fields, independent authentication paths and an explicit allowance for the arithmetic proof. It is a design budget. No payment aggregate of that size has been produced.

| Profile | Input MiB | Flat GH arithmetic columns alone, MiB | Compact budget at 64 / 256 / 1,024 tx, MiB | Compact KiB/tx at 256 |
|---|---:|---:|---:|---:|
| V1 `narrow` | 32.58 | 179.87 | 1.30 / 1.45 / 1.68 | 5.80 |
| V2 `v2` | 14.93 | 91.64 | 1.30 / 1.45 / 1.68 | 5.80 |
| V1 `wide` | 77.75 | 729.65 | 3.87 / 4.52 / 5.08 | 18.07 |
| V2 `v2q` | 31.51 | 349.63 | 3.87 / 4.52 / 5.07 | 18.07 |

The flat layout spends more bandwidth on opened full-width arithmetic cells than the original proofs occupy. That calculation assumes the current binary subfield grid, observed query count and a materialized trace. Reusing wires changes it. A short aggregate requires a different opening layout. At 256 payments the compact budget contains 30,972 SHA-256 path-node hashes plus 1,780 column hashes, or 59,072 SHA-384 path-node hashes plus 3,424 column hashes. Timing those hashes alone on this host gave about 10 ms or 30 ms. Final verification also includes proof decoding, field checks, the terminal code, any auxiliary proof, public-input processing and ledger work. The estimated total encoded traffic is 137 GiB or 274 GiB per block. A streaming or sharded prover is an engineering requirement at this size. [Wire model and assumptions](measurements.md#compact-outer-proof)

## Comparison with the draft’s recursion estimate

The draft’s 0.05–0.5 seconds per transaction is an extrapolation for BinarySpartan/Magnetar on a 12-core machine. BinarySpartan reports 401,000 SHA-256 compressions and 287,000 Keccak permutations per second in large batches on 12 M4 Max performance cores. At those rates, hashing the measured classical V1 or V2 verifier transcript costs about **7.8 or 4.9 ms/tx**. To meet 0.5 s/tx, the rest of a hypothetical backend would need to prove at least **3.1M or 2.0M full-field product equivalents per second** for the specialized relation. To meet 0.05 s/tx those thresholds become **35.7M or 22.5M/s**. Both thresholds give the entire remaining time to arithmetic and thus favor the target. Signature verification, wiring and code switching also consume that time. A 12-core wall-clock speedup and a win over optimized generic recursion remain unmeasured. [Payment draft, §8](https://www.cs.umd.edu/~imiers/pdf/pq_zcash_zexe.pdf) · [BinarySpartan, revised benchmark](https://eprint.iacr.org/2026/1656)

For a second comparison on a common unit, dividing the central compact-pass estimates by twelve gives **0.42 s/tx for V1 and 0.32 s/tx for V2** at perfect throughput scaling on twelve M2-equivalent cores. Hitting 0.5 s/tx would require effective speedups of 10.1× and 7.8× respectively, including commitment traffic. The 0.05 s/tx endpoint would require a faster backend even at perfect twelve-core scaling.

The V1 data justify benchmarking batched interpolation against a constant-linear verifier circuit first. V2 already removes most of that opportunity. In a diagnostic V2 verification, building the SHA batch’s linear forms took 2.66 ms, and accumulating the packing-root coefficients and products took another 2.39 ms, against 0.17 ms for interpolation. These measured host phases identify two concrete circuits to optimize for V2. Their challenge-dependent field work, together with the exact hash transcript, is the largest uncertainty in a comparison against optimized generic recursion. [SHA batch form evaluation](../../lib/gordiehowe/compiler/view_map.h) · [How to reproduce the phase trace](measurements.md#reproduce)
