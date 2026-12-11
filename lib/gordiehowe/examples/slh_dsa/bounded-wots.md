# Fewer WOTS+ hash slots in a private SLH-DSA verifier

In SHAKE-128s, WOTS+ accounts for 3,675 of the ordinary circuit’s 3,959 Keccak permutations. An ordinary verifier starts each chain at its four-bit digit `d` and executes `15 − d` hashes. A circuit that hides `d` and reserves 15 slots for each chain pays for their worst cases simultaneously. The checksum links the digits, but the worst legal message can still require 510 of the 525 slots in one 128-bit layer. The same maxima are 750 of 765 and 990 of 1,005 at 192 and 256 bits. [FIPS 205, Algorithms 5, 9 and 11](https://doi.org/10.6028/NIST.FIPS.205)

## Restricted relation and full fallback

For `n`-byte hashes there are `N = 2n + 3` digits per layer, including the three FIPS checksum digits. The optional circuit proves possession of a valid signature satisfying this additional condition in **every** layer. At step `j = 0,…,14`, at most `C(j) = min(N, ceil(2n(j+1)/16) + 3 + m)` chains have `d ≤ j`. The public margins `m` are 8, 10 and 12 for `n` equal to 16, 24 and 32. These are circuit parameters, independent of the entries in any signature.

1. Sort the private triples (digit, original chain index, signature block) with `sort_by_key` ([lib/sort.h](../../lib/sort.h)), a fixed bitonic network. Pad to a power of two with digit 15. Each comparator constrains one four-bit comparison and applies its decision to the entire row.
2. Before each step, require the first unreserved digit in sorted order to exceed `j` if `C(j) < N`. Evaluate `F` in the fixed first `C(j)` slots. Use the original chain index in every hash address. When `j = d` replace the slot's running value with its signature block immediately before hashing.
3. Use the signature block directly for digit 15, then undo the private swaps on the endpoints (`unroute`). Their restored FIPS order feeds the ordinary `T_l` computation.

For each eligible real chain with `d < 15`, its sorted position is strictly below every capacity from step `d` onward. Induction gives the exact FIPS chain value after each such step. Dummy entries have digit 15 and the inverse permutation removes them. The FORS checks, checksum, XMSS paths and final public-key equality are those in the ordinary circuit. The proof is sound for a restricted language of eligible witnesses. Selecting the bounded circuit whenever possible and using the full circuit otherwise discloses that eligibility bit; the transcript covers the remaining witness, including the sort switches and individual digits. A holder who needs to hide eligibility can use the full circuit every time.

For uniformly random independent message digits, the average ordinary algorithm evaluates about 267, 390 or 506 F calls at the three sizes. For a checksum sum `S = Σ(15 − d_i)`, the exact total is `S + 45 − digitsum₁₆(S)`; averaging over independent uniform message digits gives these expectations. The fixed capacities sit between that adaptive cost and the universal worst case.

The following bounds estimate fallback frequency under a model in which the `2n` message nibbles in each layer are independent and uniform. Count the three checksum digits pessimistically, sum the binomial upper tails over the 15 steps, and take a union bound over layers. This yields at most 4.6% / 14.4% for 128s/f, 4.4% / 13.7% for 192s/f and 3.7% / 7.7% for 256s/f. Soundness and the full fallback hold for every message distribution. A repeated XMSS root in a fixed hypertree can correlate eligibility across signatures.

## Operation counts

For a 32-byte message and an empty context, these counts include every layer and the entire signature. SHA2 counts sum SHA-256 and SHA-512 compression calls with the checked public-seed midstate shared across calls. SHAKE counts Keccak-f[1600] permutations. Columns give ordinary and bounded counts in that order.

| Suite | WOTS F per layer | SHAKE per signature | SHA2 per signature |
|---|---:|---:|---:|
| 128s | 525 / 393 | 3,959 / 3,035 | 3,999 / 3,075 |
| 128f | 525 / 393 | 11,963 / 9,059 | 12,082 / 9,178 |
| 192s | 765 / 543 | 5,748 / 4,194 | 5,752 / 4,198 |
| 192f | 765 / 543 | 17,421 / 12,537 | 17,425 / 12,541 |
| 256s | 1,005 / 693 | 8,577 / 6,081 | 8,590 / 6,094 |
| 256f | 1,005 / 693 | 17,802 / 12,498 | 17,825 / 12,521 |

## Native V2 ROM measurements

Single-threaded GordieHowe `v2`, Apple M2 Pro, macOS 15.7.7, Release, Homebrew Clang 21.1.8, compilation cache disabled. Medians of three accepted serialized proofs. Proving includes witness generation, commitment and proof generation. Verifying includes statement preparation. The XMSS microbenchmark hides both the incoming root (hence all chain starts) and the signature fragment. Its public boundary supplies the tree and leaf indices and the outgoing root. Each row uses its own freshly signed OpenSSL fixture. Cold setup includes graph construction and compilation. [Per-trial data](bounded-wots-measurements.tsv)

| Relation | Schedule | Prove (s) | Verify (s) | Bytes | Cold setup (s) |
|---|---|---:|---:|---:|---:|
| SHAKE-128s complete possession | Full | 2.752 | 0.671 | 303,344 | 103.3 |
| SHAKE-128s complete possession | Bounded | 2.736 | 1.103 | 270,944 | 94.3 |
| SHAKE-128s private-root layer | Full | 0.329 | 0.097 | 123,024 | 15.7 |
| SHAKE-128s private-root layer | Bounded | 0.278 | 0.095 | 109,424 | 14.5 |
| SHA2-128s private-root layer | Full | 1.019 | 0.461 | 100,864 | 34.3 |
| SHA2-128s private-root layer | Bounded | 0.744 | 0.348 | 90,432 | 53.1 |

For the complete SHAKE-128s relation the proof shrank by 10.7%. Prover times differed by 0.6%, within the observed run-to-run variation. Verification took 64% longer. Peak process RSS was 11.76 GiB for the full schedule and 11.90 GiB for the bounded schedule. Each complete proof hides its 32-byte message, entire signature and the intermediate roots and addresses.

The layer saved 15.5% of SHAKE proving time and 27.0% for SHA2. SHA2 bounded compilation took 18.8 s longer on this shared host. The hash counts alone do not account for sorting, wire commitments or compiler placement. All twelve bounded host verifiers matched independent OpenSSL signatures and rejected a change to the final authentication path. An opt-in native V2 SHAKE layer test accepts a private eligible node, rejects a corrupt proof and rejects a capacity overflow even when its public endpoint exactly matches the truncated computation.

```sh
cmake --build build --target slh_dsa_test slh_dsa_bench -j2
build/bench/slh_dsa_bench counts --bounded-wots
GH_THREADS=single build/bench/slh_dsa_bench bench --profile v2 --reps 3 \
  --variant SLH-DSA-SHA2-128s --component layer --private-layer-node --bounded-wots
build/gordiehowe/examples/slh_dsa/slh_dsa_test --gtest_also_run_disabled_tests \
  --gtest_filter=SlhDsa.DISABLED_BoundedPrivateLayerRejectsOverflow
```

Pass `--bounded-wots` on both file-interface commands. The prover checks eligibility before compiling. Omitting the flag chooses the ordinary verifier and supports every FIPS-valid signature. The benchmark samples a new signature when a fixture exceeds the requested capacity.
