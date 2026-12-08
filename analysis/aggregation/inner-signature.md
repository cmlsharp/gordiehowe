# Payment proofs with an inner ML-DSA-44 authorization

For 256 classical V2 payments, putting the signature check in each wallet proof gives a **126,828-byte measured wallet proof** and a **1.96 MiB projected block proof**. The projected producer cost is **21.95 core-seconds per payment**, or 93.7 minutes for the block on one M2 Pro core. Keeping an explicit signature check in the aggregate as well raises this to **21.99 s per payment**. The original outer-only estimate was 1.45 MiB and 3.89 s per payment. [Original report](gordiehowe-payment-aggregation.pdf)

## What the wallet proves

The public input is an ML-DSA-44 verification key `vk` and a 32-byte payment ID `d`. The wallet proves knowledge of a payload and a signature such that

```text
d = SHA256(vk || payload)
ML-DSA-44.Verify(vk, d, signature, empty context) = 1
```

Both checks use the same circuit inputs. The 1,312-byte key and 8,279-byte private payload give 150 padded SHA-256 compression blocks. This digest models the payment workload. A deployment would bind the current key through the account commitment and prove the note, nullifier and balance constraints in Figure 2. The signed ID must commit to the prescribed transaction body and be available before wallet proving. The benchmark uses pure ML-DSA on the 32-byte ID, with a decoded private signature and the repository's bounded SampleInBall gadget. The relation proves existence of a valid signature. Binding particular published signature bytes would additionally require the wallet relation to commit to their canonical encoding. [Joint circuit](../../lib/gordiehowe/bench/hash_comparisons/aggregation_signed_bench.cc) · [Payment draft, Figure 2 and §8](https://www.cs.umd.edu/~imiers/pdf/pq_zcash_zexe.pdf) · [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204)

## Measured wallet cost

Each entry is one native serialized proof. Timings are warm medians of four runs after one warm-up on one Apple M2 Pro thread on December 8, 2026. They include witness preparation and fresh verifier statement preparation. Circuit compilation, OpenSSL signing and host decoding of the signature precede the timer. Proof bytes are for seed 41. All 60 timed proofs, including the controls and arithmetic kernels, and all 12 traced proofs verified. Across all four profiles, the verifier rejected an altered public ID, an altered public key, and a proof made with a valid signature on a different ID while the payment preimage stayed correct. [Raw timings, including the hash-only controls](signed-timings.csv) · [Verifier counts from three seeds](signed-traces.csv)

| Profile | Hash-only control, KiB | Control prove / verify, ms | With signature, KiB | With signature prove / verify, ms |
|---|---:|---:|---:|---:|
| V1 classical | 127.97 | 38.84 / 10.20 | 280.93 | 77.50 / 32.24 |
| V2 classical | 57.35 | 41.33 / 7.42 | **123.86** | **74.11 / 21.24** |
| V1 wide | 308.63 | 83.23 / 29.52 | 683.96 | 182.00 / 87.80 |
| V2 wide | 123.66 | 79.12 / 22.11 | 260.45 | 167.41 / 59.08 |

## Projected aggregate for 256 payments

With inner authorization, the block producer proves all 256 wallet verifications. The input byte count then includes only wallet proofs. With both checks, the producer also proves verification of one published 2,420-byte ML-DSA-44 signature per payment on the same ID under the same key. Retaining those signatures adds 0.59 MiB to the input. Public keys and transaction bodies are outside both byte counts.

| Profile | Input MiB, inner only | Aggregate MiB | Compression, inner only | Core-s/payment, inner only | Core-s/payment, both |
|---|---:|---:|---:|---:|---:|
| V1 classical | 70.23 | 2.08 | 33.8× | 30.43 | 30.47 |
| V2 classical | **30.96** | **1.96** | **15.8×** | **21.95** | **21.99** |
| V1 QROM-sized | 170.99 | 6.54 | 26.2× | 77.44 | 77.54 |
| V2 QROM-sized | 65.11 | 6.32 | 10.3× | 66.88 | 66.98 |

For V2 classical with both checks the input is 31.55 MiB and compression is 16.1×. At this batch size the extra signature circuit fits in the same rounded code lengths in all four profiles. The larger compression factor reflects larger wallet proofs. Absolute aggregate size rises from 1.45 to 1.96 MiB. Wide rows use larger fields, hash outputs and query budgets. Establishing QROM security for the composed aggregate and the compact code switch remains open. [Security model and opening assumptions](measurements.md#compact-outer-proof)

The larger cost comes from proving the mixed-field wallet verifier. Per classical V2 verifier, SHA-256 compression calls rise from 1,556 to 9,414, transcript Keccak permutations from 297 to 1,706, and binary field products and MACs from 1.10M to 2.58M. The new verifier also uses 0.93M Goldilocks extension operations and 0.34M base-field products. The estimate charges 13.38 s per payment for verifier execution and proving its shared arithmetic, plus 8.57 s for compact commitments. Total modeled encoder traffic is 683 GiB per block. Using a Merkle multiproof per outer tree gives a 1.39 MiB classical V2 estimate at the same query count. No 256-payment outer proof was generated.

The model prices extension arithmetic with a measured 131,072-product odd-field kernel and prices each stream at its own measured commitment throughput. It charges a base-field product as one extension product in the central estimate. Pricing it at one quarter gives 21.32 s per classical V2 payment. Key expansion and the hash of the public key are deterministic statement preprocessing that the final verifier can perform from public block data. The model keeps the original 25% allowance for wiring, canonical decoding and cross-field checks, and the original 64/128 KiB front-end allowance. Repricing the original V2 outer-only case at the newly measured odd-field bandwidth changes 3.89 to 3.90 s per payment. [Estimator](estimate.py) · [Calibration methodology](measurements.md)

## Reproduce

Build `aggregation_signed_bench` and `aggregation_hash_bench` in a Release checkout. In a second checkout of the same revision apply `verifier-counts.patch` followed by `signed-verifier-counts.patch`, and build `aggregation_signed_bench` there. The collector compares the traced and uninstrumented seed-41 proof digests. [Base build instructions](measurements.md#reproduce)

```sh
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/aggregation_signed_bench bench --profile v2 --check-binding --reps 5 --seed 41 --params
python3 analysis/aggregation/collect.py --signed-payments --build build --trace-build ../gh-counter-study/build --logs /tmp/gh-signed --output /tmp/gh-signed
cp analysis/aggregation/timings.csv /tmp/gh-signed/
python3 analysis/aggregation/estimate.py --data /tmp/gh-signed --batch 256 --signature inner
python3 analysis/aggregation/estimate.py --data /tmp/gh-signed --batch 256 --signature both
```
