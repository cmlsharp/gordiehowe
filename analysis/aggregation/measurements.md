# Measurement protocol and cost model

## Native calibration

All measurements used the working tree rooted at `3ad527c1`, 2026-12-07, CMake Release, macOS arm64, Apple M2 Pro (8 performance and 4 efficiency cores, 32 GiB), Homebrew LLVM 21.1.8 and OpenSSL 3.6.4. The V1 rows run the current compiler’s published-format implementation. The timed proof code ran on one thread on a shared host. Each datum below is the median of runs 2–5 from one process. The first proof was a warm-up. Seed 41 deliberately generates repeatable traces. Three independently seeded proofs per profile were also generated in an instrumented build. All 120 timed proofs and 12 traces verified. Timings include witness construction, fresh statement preparation, commit and prove. Circuit compilation and signing are outside the timer. [Native records](timings.csv) · [Instrumented records](traces.csv)

| Profile | 512 SHA-256 blocks, ms | 128 Keccak-f, ms | 32,768 / 131,072 independent products, ms | ML-DSA-44 proxy, ms | Effective committed GB/s |
|---|---:|---:|---:|---:|---:|
| `narrow` | 124.88 | 103.82 | 51.66 / 201.36 | 36.97 | 0.546 |
| `v2` | 134.09 | 103.59 | 43.40 / 198.86 | 31.28 | 0.516 |
| `wide` | 270.07 | 195.86 | 116.13 / 407.34 | 83.31 | 0.577 |
| `v2q` | 285.36 | 190.05 | 127.09 / 548.62 | 79.41 | 0.366 |

The SHA program has a 9,591-byte private preimage and a public digest at 150 blocks. It uses the existing batched SHA gadget, full profile and normal proof serializer. The Keccak circuit proves raw 24-round permutations. The product circuit commits full-width independent operands and their product. This models a materialized verifier trace. Many real verifier operations are constant-linear, squarings or cheap index computations. A compiler with better wiring and constant propagation may be substantially faster. The GB/s figure divides the 131,072-product tableau’s encoded cells times field width by the median commit time. It includes the native encoding and commitment algorithms.

The optional patch counts calls during fresh preparation and verification, after proving stops. It counts SHA compression blocks across updates, padding and copied hash states. It counts cSHAKE256 permutations at the 136-byte rate, excluding the fixed customization prefix that can be precomputed. Field counts are binary `mulf` and `mac` calls. The RS columns count those calls inside `LCH14ReedSolomon::interpolate` and the map’s logical input and output lengths. Operations performed directly in a SIMD intrinsic, XORs, gathers, byte parsing and allocation lie outside those field counters. The patch leaves the measured binary digest identical at seed 41. [Counters](verifier-counts.patch)

| Profile, seed 41 | Opened columns | Internal Merkle nodes | SHA blocks in Merkle | cSHAKE points | RS input + output cells |
|---|---:|---:|---:|---:|---:|
| `narrow` | 63 | 443 | 1,957 | 30 | 37,942 + 522,480 |
| `v2` | 34 | 273 | 988 | 43 | 1,474 + 22,116 |
| `wide` | 131 | 817 | 2,258 | 31 | 24,570 + 334,288 |
| `v2q` | 66 | 477 | 1,071 | 44 | 1,228 + 18,438 |

## Pricing a verifier relation

Let `M` be the total products and MACs, `I` those inside RS interpolation, and `L,O` its input/output cells. Let `t_S,t_K,t_F` be the measured per-block, permutation and product costs from the larger kernels. For a batch of `B` equal plan shapes, the central model uses

```text
M_literal = M
M_shared  = min(M, M − I + c (L + O) + I/B)
T/tx      = native_leaf_verify + b (H t_S + K t_K + M_chosen t_F + T_auth)
```

The model charges one shared full interpolation per call site, conservatively ignoring any sharing between sites. The projected circuit gathers both input and output endpoints under fresh lane weights. `c=1` prices the operations per endpoint. The 25% factor `b=1.25` is an engineering allowance for copying, gathers, range and byte checks, circuit control and transaction binding. It has no empirical confidence interpretation. `H` is the SHA-256 count plus 2.5 times the SHA-384 count. The SHA-384 factor uses the relative word width and round count as a proxy. An implemented SHA-384 gadget could differ. `K` is the key-dependent Keccak count. The sensitivity rows use `(c,b,SHA384)=(0.5,1,2)` and `(2,1.5,4)`. Alternative benchmarks and input counts can be substituted in the script.

To price a generic compiler that lowers public RS coefficients efficiently, use `--rs-cost f`. This charges `f I` for literal execution and `f I/B` for the one shared map. Projection wins when `f > c(L+O)/(I(1−1/B))`. At 256 transactions and `c=1`, break-even is 0.205, 0.210, 0.211 and 0.193 product equivalents for the four profiles. At lower values the model retains the literal computation. Wire columns always describe the explicitly projected layout.

The authorization proxy proves the repository’s emulated ML-DSA-44 relation using the benchmark’s 32-byte message and empty context. Its two field groups and their links are included. Its signature is decoded by host code and its public key is preprocessed. For the priced block design, the final verifier derives public-key tables and signed transaction IDs from the available transaction bodies, and uses their authenticated values or multilinear evaluations as public inputs. The producer must enforce exact `sigDecode`, key equality, message binding and FIPS rejection conditions. A key hidden behind a digest would require proving the preprocessing, including `ExpandA` and `tr=SHAKE256(pk,64)`. Bounded rejection gadgets need a consensus-defined bound or a separately verified slow path for rare valid transcripts. If raw extra bytes are signed, `--signed-extra-bytes n` charges up to `ceil(n/136)` additional SHAKE256 permutations. Additional native body reads, consensus-state I/O and availability/network transfer have workload-dependent costs. [ML-DSA host preparation](../../lib/gordiehowe/examples/mldsa/mldsa_witness.h) · [ExpandA circuit](../../lib/gordiehowe/examples/mldsa/expand_a.h)

## Compact outer proof

**Current flat layout.** Suppose each non-RS product uses three full-width private cells and the materialized RS trace stores each endpoint once. Take `C=B(3(M−I)+L+O)`. At the observed inverse rates 12 (V1) and 14 (V2), the native 16-bit binary code grid caps the candidate encoded length at 65,535. Optimistic message-width caps are 4,681 and 4,369 cells, respectively. Under the observed query count `t` and `t` blinding cells per row, just the binary arithmetic columns cost `ceil(C/(k_max−t)) × t × field_bytes` in this layout. This excludes all hash and signature cells, authentication paths and responses. Reuse, subfield encoding, a different rate or folding the trace before commitment can change the result. [Native layout](../../lib/ligero/ligero_param.h) · [Binary search grid](../../lib/gordiehowe/compiler/ligero_choice.h)

**Code-switching scenario.** Make one outer proof of the typed verifier relation. Assume its public, non-ZK front end reduces to one group of binary tables and one group of odd-field tables. The two groups must enforce their shared bit strings. The binary stream holds `3(M−I)+L+O` cells per transaction plus the measured SHA, Keccak and authorization witness cells scaled by their counts. The odd stream holds the authorization gadget’s odd-field cells. At the central settings these are approximately 3.98M and 13.3k cells per V1 narrow payment, or 3.38M and 13.0k per V2 payment. This is a concrete materialization policy. Intermediate gates for the one shared transform, phase commitments, the remaining routing machinery and the public-input evaluator must fit the assumed front end for its budget to hold.

For a stream of `W>64` cells, split it into 16 rows of `k=ceil(W/16)` and use a binary Merkle tree on `n=next_power_of_two(8k)` RS columns. After the sumcheck and code switch, repeat with `W=k`. At the last stage send the remaining cells. Assume fresh uniform column queries, a 0.40 disagreement fraction on a bad test, and up to 256 such tests. Set `q=ceil((target+8)/−log2(0.60))`, giving 178 and 352 queries per stage before capping at `n`. This budgets only the column-miss term. The two OOD answers per row and four degree-two sumcheck rounds are explicit sizing assumptions. The soundness of this particular reduction, including correlated agreement, OOD, field size and Fiat–Shamir losses, requires separate analysis.

Charge each stage one digest, 44 field elements of OOD and sumcheck data, and `min(q,n) × (16 field_bytes + log2(n) digest_bytes)` for column openings and uncompressed paths. Use 16/32-byte fields and 32/48-byte digests at the narrow/wide profiles, including the emulated odd domain. Add **64/128 KiB** to the final proof as an assumed allowance for front-end messages, field bridges, batch binding and encoding. Additional groups or a larger auxiliary proof increase this budget. Merkle multiproofs could shrink it. Equal estimates across versions often arise from rounding both streams up to the same power of two. The verifier still needs efficient access to constraint coefficients and the public input, or a proof of their evaluation. The path-only benchmark hashes the modeled column and node payloads with CPython 3.9.6 `hashlib` on the same M2 Pro.

The proposed backend needs a larger binary evaluation domain, suitable odd-field domains and a streaming or sharded commitment implementation. At batch 256 its two streams encode 137 GiB at the narrow profiles or 274 GiB at the wide profiles across all stages. The model charges this total once at the measured GH commitment throughput as a separate scenario. This includes some work already present in the kernel timings. It omits any loss from sharding, a slower wide-domain encoder, external memory or scatter/gather access. No peak RAM or end-to-end aggregate latency is inferred from the traffic count.

## Reproduce

For a bandwidth–time sweep, compare individual authentication paths with one Merkle multiproof per outer tree. At subtree size \(t\), an empty subtree contributes one digest if its sibling is occupied. With \(n\) leaves and \(q\) distinct uniform openings its probability is \((\binom{n-t}{q}-\binom{n-2t}{q})/\binom{n}{q}\). The model sums over all subtrees and rounds the expectation up once per tree. These are expected wire sizes. The checks in the front end carry a fixed 64 KiB classical or 128 KiB wide allowance. Lower rates increase encoding traffic. Higher disagreement values assume the required correlated-agreement bound for the actual code switch. The Johnson radius alone does not establish that bound. [Cost frontier and ROM/QROM qualifications](gordiehowe-payment-aggregation.pdf)

Run the model from the repository root with Python 3.9 or later. All checked-in CSV files are local measurements.

```sh
python3 analysis/aggregation/estimate.py --batch 64 256 1024
python3 analysis/aggregation/estimate.py --profile narrow v2 --batch 256 --time-paths
python3 analysis/aggregation/estimate.py --batch 256 --endpoint 2 --sha384 4 --wiring 1.5
python3 analysis/aggregation/estimate.py --batch 256 --rs-cost 0.2
python3 analysis/aggregation/estimate.py --profile v2 v2q --batch 256 --multiproof
python3 analysis/aggregation/estimate.py --profile v2 v2q --batch 256 --multiproof --inverse-rate 256 --disagreement 0.90
```

To remeasure in the project’s development shell, build the study commit in two fresh directories. Apply the optional counter patch **only to a second clean worktree**. The new targets and script must be present in both trees. The archive used the same CMake arguments plus Homebrew LLVM/OpenSSL on macOS.

```sh
cmake -S lib -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --target aggregation_hash_bench aggregation_kernel_bench mldsa_emulated_bench aggregation_projection_test -j 2
ctest --test-dir build -R AggregationProjection --output-on-failure
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_hash_bench bench --profile v2 --blocks 150 --reps 1 --seed 41 --diagnostics profile
git worktree add --detach ../gh-counter-study HEAD
git -C ../gh-counter-study apply analysis/aggregation/verifier-counts.patch
cmake -S ../gh-counter-study/lib -B ../gh-counter-study/build -DCMAKE_BUILD_TYPE=Release
cmake --build ../gh-counter-study/build --target aggregation_hash_bench -j 2
python3 analysis/aggregation/collect.py --build build --trace-build ../gh-counter-study/build --logs /tmp/gh-agg-logs --output /tmp/gh-agg-results
```

The collector uses `GH_THREADS=single` and sets `GH_ROUND_TARGET=246` or `502` (half bits) for the V2 profiles. The published-format runs use their defaults. Input SHA-256s identify the payment draft (`87ea723fc7ff279e732a4e6834df7caff2e3331de7ce727df4770a1c1fe4a684`) and the repository’s October V1 PDF (`b831ba7e082061a9c91111919be30f50f254716710e5d6793188cb0f1a4ac9e3`). The latter’s abstract matches the public listing. The byte identity of the hosted V1 PDF has not been verified. [Public listing](https://eprint.iacr.org/2026/2615)

The two native projection tests and four model tests pass. On this macOS checkout, `scripts/test_scripts.sh` under Python 3.13 with `TMPDIR=/private/tmp` reports ten failures or errors in the existing evaluation-parameter tests and one in the generated-program inventory. Each also reproduces using the corresponding files from `main` at `3ad527c1`.
