# Proofs of possession of the NIST additional-signature candidates

This directory holds the tooling and measurements for [the plan](../../docs/signature-pop.md): the pinned reference packages, the fixtures made from them, and the benchmark records.

## Fixtures

```sh
analysis/signature-pop/fetch.sh /path/to/refs            # download, check SHA-256, extract
analysis/signature-pop/make_fixtures.sh /path/to/refs /path/to/fixtures uov mayo snova qruov faest mqom sdith sqisign
```

`gen_fixture.c` links against an unmodified reference implementation through the NIST API. It writes a fixture only after the reference verifier has opened the signed message and rejected a changed signature and a changed message. The fixtures under `fixtures/` are the ones CTest uses. Keys come from each package's own `randombytes`, so regenerated fixtures differ.

## Running

```sh
cmake --build build --target sigpop_bench
build/bench/sigpop_bench list
GH_THREADS=single build/bench/sigpop_bench bench --fixtures analysis/signature-pop/fixtures \
    --profile v2 --reps 27 --check
GH_THREADS=single build/bench/sigpop_bench bench --fixtures /path/to/fixtures \
    --schemes uov-III-pkc,uov-V-pkc --relation hidden --profile v2q
ctest --test-dir build -R SigPop --output-on-failure
```

`sigpop_bench` is the master benchmark: without `--schemes` it runs every implemented scheme's level-1 sets at one relation (or both) and one parameter set, and ends with a table. Each configuration prints one `GH_SIGPOP` record. `prove_ms` covers preparing the statement, witness generation, commitment and proving. `verify_ms` covers preparing the statement and verification. `key_ms` is the first preparation of the key, which runs the key's public computations. `--check` runs the negative cases.

FAEST, MQOM and SDitH still take several minutes to build and compile, and about 10 to 28 GB to prove. Native SQIsign builds and compiles in about 16 seconds and proves in under 2 GiB. `sigpop_bench list` shows each set's need, and `bench` skips a set that needs more than half of the machine's memory, with a note, unless `--any-memory` is given. Their fixtures other than MQOM's and SQIsign's are not checked in. `make_fixtures.sh` builds them.

Each record also carries the resident memory of each phase (`source_mb`, `compile_peak_mb`, `loaded_mb`, `prove_peak_mb`, `verify_peak_mb`; Linux only) and whether malloc was told to keep freed memory (`malloc=retain`, the default; `--default-malloc` turns it off). [What these mean, and the numbers](#the-four-large-systems)

## Performance changes on 15 December

Each pair reads **before → after**. The baseline includes the 14 December changes on top of `c40a0d31`, including the 32-AND AES S-box and the native SQIsign system with 48-byte elements. The second build adds the changes described below. Both builds used the pinned flake on `icom` (AMD EPYC 9754, Clang 21.1.8, Release, `-O3 -march=native`). Each pair ran back to back on the same pinned logical CPU with `GH_THREADS=single`, `malloc=retain` and the same public key, signature and 32-byte message. Different pairs and tests ran concurrently. This shared machine showed substantial timing variation between runs.

Prove, verify and proof size are medians of nine proofs after one warm-up, or five for SQIsign. Every timed proof verified. Key is a single measurement of the first statement preparation, before the warm-up. It includes packing the key and excludes building and compiling the system. The warm proof and verification measurements include preparing the statement with that cached key. The last two columns show process peak resident memory at compilation and during a separate proof. A few hundred bytes of variation are common from the random queries. The [CSV](2026-12-15.csv) includes the size ranges, build and compilation times, CPU assignments and the updated hidden-message rows from the [status table](../../docs/signature-pop.md#status). The harness uses `_mb` for MiB. The negative checks ran separately.

At `v2` the MAYO-5 prover and verifier both took about half the time of the previous build. The MAYO proofs shrank by 5–10% across the two profiles. Native SQIsign lost 13–14% of its proof bytes with less than 1% timing change in either direction. The before and after proof-size ranges overlapped for every QR-UOV and SNOVA row. The gains there are in key preparation, proving and verification.

Compilation can cost more. At `v2q`, MAYO-5 compilation went from 11.27 s to 18.18 s and peaked at 2,151 MiB, up from 1,285 MiB. Its prove peak fell from 1,595 to 1,320 MiB. At `v2`, SNOVA-V-B compilation used 175 MiB, up from 77 MiB. Its key preparation fell from 2,166 to 711 ms. Applications that compile once per proof should include these costs.

To reproduce a row, build `sigpop_bench` as above. Use the same generated fixtures for both builds. For example, on a free CPU run

```sh
GH_THREADS=single taskset -c 80 build/bench/sigpop_bench bench \
  --fixtures /path/to/fixtures --schemes mayo-5 --relation public --profile v2 --reps 9
```

### Public message at `v2`

| Set | Key (ms) | Prove (ms) | Verify (ms) | Proof (B) | Compile (MiB) | Prove (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `mayo-1` | 73.62 → 32.77 | 154.16 → 115.02 | 44.53 → 31.19 | 55,158 → 50,020 | 360 → 355 | 356 → 322 |
| `mayo-2` | 6.79 → 4.22 | 57.91 → 51.89 | 15.70 → 13.71 | 47,028 → 43,220 | 261 → 240 | 217 → 205 |
| `mayo-3` | 188.00 → 59.47 | 204.45 → 147.68 | 64.53 → 42.20 | 67,332 → 61,860 | 727 → 1,133 | 715 → 678 |
| `mayo-5` | 768.67 → 150.58 | 524.83 → 269.85 | 174.89 → 85.07 | 84,294 → 75,798 | 1,320 → 1,847 | 1,410 → 1,309 |
| `qruov-1-l10-aes` | 238.75 → 18.43 | 280.66 → 139.66 | 116.98 → 50.82 | 103,046 → 102,854 | 127 → 128 | 265 → 129 |
| `qruov-1-l3-aes` | 19.24 → 3.36 | 60.64 → 29.20 | 22.46 → 8.91 | 74,918 → 75,142 | 83 → 83 | 80 → 70 |
| `qruov-3-l3-aes` | 55.69 → 13.80 | 91.42 → 56.02 | 37.16 → 19.46 | 96,902 → 96,806 | 115 → 115 | 150 → 119 |
| `qruov-5-l3-aes` | 161.45 → 43.82 | 190.02 → 101.70 | 82.54 → 37.92 | 117,030 → 117,414 | 173 → 190 | 292 → 213 |
| `snova-I-B` | 134.00 → 55.07 | 23.78 → 15.75 | 9.31 → 5.34 | 31,328 → 31,168 | 38 → 57 | 65 → 64 |
| `snova-I-K` | 254.20 → 107.00 | 37.79 → 22.07 | 16.25 → 8.24 | 34,802 → 34,738 | 46 → 83 | 97 → 93 |
| `snova-I-S` | 60.98 → 25.53 | 14.29 → 10.08 | 5.23 → 3.20 | 28,016 → 28,080 | 32 → 40 | 45 → 44 |
| `snova-III-B` | 464.84 → 185.07 | 49.84 → 28.29 | 21.92 → 11.21 | 39,284 → 39,060 | 48 → 97 | 117 → 110 |
| `snova-V-B` | 2,165.83 → 710.76 | 121.55 → 61.04 | 56.21 → 28.09 | 46,052 → 46,116 | 77 → 175 | 223 → 204 |
| `sqisign-1` | 101.01 → 100.19 | 3,780.70 → 3,766.24 | 466.81 → 465.08 | 621,100 → 535,828 | 1,950 → 1,949 | 1,698 → 1,719 |

### Public message at `v2q`

| Set | Key (ms) | Prove (ms) | Verify (ms) | Proof (B) | Compile (MiB) | Prove (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `mayo-1` | 80.18 → 35.72 | 246.32 → 156.16 | 74.57 → 47.09 | 117,922 → 111,796 | 423 → 766 | 446 → 392 |
| `mayo-2` | 6.27 → 4.45 | 95.26 → 82.43 | 29.65 → 24.36 | 98,432 → 91,744 | 281 → 241 | 271 → 247 |
| `mayo-3` | 139.30 → 62.91 | 262.95 → 196.21 | 88.59 → 61.63 | 145,112 → 133,224 | 695 → 1,328 | 758 → 696 |
| `mayo-5` | 544.82 → 167.38 | 674.41 → 355.32 | 242.16 → 114.43 | 178,486 → 164,102 | 1,285 → 2,151 | 1,595 → 1,320 |
| `qruov-1-l10-aes` | 260.44 → 16.88 | 485.11 → 209.00 | 205.97 → 67.02 | 223,828 → 223,396 | 112 → 112 | 266 → 124 |
| `qruov-1-l3-aes` | 12.71 → 3.57 | 73.97 → 54.76 | 24.50 → 14.98 | 166,220 → 166,316 | 87 → 87 | 92 → 81 |
| `qruov-3-l3-aes` | 54.02 → 10.89 | 159.16 → 98.54 | 60.91 → 30.22 | 203,312 → 203,408 | 115 → 116 | 160 → 125 |
| `qruov-5-l3-aes` | 154.63 → 42.89 | 315.71 → 170.71 | 129.56 → 57.58 | 238,970 → 238,618 | 152 → 155 | 296 → 205 |
| `snova-I-B` | 183.34 → 63.37 | 37.02 → 25.40 | 12.29 → 6.74 | 77,166 → 77,214 | 56 → 63 | 88 → 80 |
| `snova-I-K` | 508.22 → 126.01 | 57.33 → 34.20 | 20.98 → 10.21 | 85,456 → 85,504 | 62 → 87 | 130 → 114 |
| `snova-I-S` | 81.82 → 29.79 | 24.14 → 18.35 | 7.12 → 4.41 | 69,388 → 69,196 | 45 → 53 | 61 → 57 |
| `snova-III-B` | 558.59 → 164.41 | 58.07 → 34.94 | 21.16 → 10.57 | 85,504 → 85,408 | 61 → 83 | 127 → 111 |
| `snova-V-B` | 5,858.16 → 676.11 | 167.82 → 64.48 | 67.62 → 23.23 | 106,596 → 106,116 | 97 → 163 | 272 → 224 |
| `sqisign-1` | 98.80 → 102.99 | 4,944.92 → 4,909.07 | 533.01 → 529.37 | 791,168 → 687,870 | 1,956 → 1,955 | 1,783 → 1,776 |

### What changed

- **MAYO** shares one 64-lane AES-128 key schedule across all groups of counter blocks. For MAYO-5 this removes 640 copies of the schedule, or 1,638,400 committed bits across its S-box products and round keys. A single scalar schedule shortened the MAYO-2 public proof to about 40.5 KB at `v2`, but its unaligned broadcasts took 56.2 ms to prove and 16.7 ms to verify in a seven-proof comparison. The 64-lane variant took 50.4 and 13.6 ms with a 43.1 KB proof. The packed public map skips zero coefficients of the polynomial weight and stores the upper triangle.
- **SNOVA** uses all 16 combinations of each group of four basis rows, expanding only a small tile at a time. Public key nibbles select the entries. The off-diagonal coefficients of the asymmetric matrix are combined before proving.
- **QR-UOV** caches the upper block triangle using the anti-diagonals of each block. L10 at `v2` goes from 10,800,000 field entries to 1,043,100. Both the linear map and its transpose use bounded wide sums. The revised quotient range covers the worst case for each parameter set.
- **SQIsign** uses [41-byte canonical encodings](../../docs/sqisign-native-field-plan.md#wire-encoding-15-december-2026) throughout the native transcript. Regenerate proofs for the new system version.

The binary upper triangles and the QR-UOV blocks use one shared coefficient index map per matrix shape in the compiler's program description. All four quadratic-map schemes still commit the forms and their products. [Replacing those commitments](../../docs/signature-pop-quadratic-forms.md) is deferred.

### Checks

The packed-map tests compare forward products and transposes with dense calculations in both fields, including incomplete groups, asymmetric blocks, invalid keys and invalid layout indices. The 41-byte field tests cover canonical boundaries, bounds on writes and products against OpenSSL. All measured sets passed `--check` for public and hidden messages under both profiles. Those checks include a changed key and proof, changed messages, and invalid signature witnesses. QR-UOV also tests a negated signature vector that passes its quadratic equations and fails the sign rule.

## Performance changes on 14 December

These measurements compare `c40a0d31` with the optimized implementations on 14 December 2026. Each pair reads **before → after**. Each run used one pinned thread on `icom` (AMD EPYC 9754, Clang 21.1.8 from the pinned flake, Release with `-O3 -march=native`). Each configuration ran in its own process with the same 32-byte message fixture for both builds and `malloc=retain`. Other builds and benchmarks ran concurrently on this shared machine. Small timing differences may be noise.

Times and proof sizes are medians after one warm-up, excluding the one-time build, compilation and key preparation. Peak is the process's resident high-water mark for one additional proof, including the loaded system. Each timed proof verified. The optimized runs also passed `--check`.

### Public message, five proofs

| Set | Profile | Prove (s) | Verify (s) | Proof (B) | Peak (MiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| `sqisign-1` | `v2q` | 21.596 → 4.901 | 5.805 → 0.532 | 3,341,276 → 791,408 | 18,694 → 1,780 |
| `sqisign-1` | `v2` | 8.994 → 3.778 | 1.924 → 0.470 | 2,829,672 → 621,260 | 13,891 → 1,713 |
| `faest-128f` | `v2` | 8.055 → 7.739 | 2.325 → 2.130 | 424,200 → 412,680 | 21,291 → 18,727 |
| `mqom-L1-gf16-fast-ct` | `v2` | 7.670 → 5.823 | 2.680 → 1.408 | 354,616 → 358,264 | 14,414 → 11,622 |
| `sdith-cat1-fast` | `v2` | 5.961 → 5.257 | 2.022 → 1.201 | 370,200 → 360,408 | 12,490 → 10,012 |
| `sdith-cat1-fast-cipherpow` | `v2` | 5.534 → 4.826 | 1.727 → 1.121 | 359,832 → 350,584 | 12,123 → 9,911 |
| `faest-em-128f` | `v2` | 5.309 → 5.090 | 1.577 → 1.478 | 340,904 → 332,214 | 14,096 → 11,883 |

**One-time cost.** Building and compiling the SQIsign system took 106.7 → 16.3 s at `v2` and 129.3 → 15.7 s at `v2q`. For the five AES systems above, that step took 6–29 s longer on this run, including 398 → 426 s for FAEST-128f. An application that builds the system for every proof may see a slowdown. These setup times are single observations and were more variable across the two profiles than the proof timings.

### Hidden message, three proofs

| Set | Profile | Prove (s) | Verify (s) | Proof (B) | Peak (MiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| `faest-128f` | `v2q` | 14.226 → 13.697 | 5.405 → 4.948 | 863,152 → 840,496 | 27,824 → 25,421 |
| `mqom-L1-gf16-fast-ct` | `v2q` | 13.208 → 9.821 | 4.849 → 3.576 | 720,522 → 727,050 | 19,022 → 16,341 |
| `sdith-cat1-fast` | `v2q` | 11.125 → 10.256 | 4.204 → 3.724 | 744,778 → 723,034 | 17,285 → 14,692 |
| `sdith-cat1-fast-cipherpow` | `v2q` | 9.961 → 9.911 | 3.382 → 3.445 | 722,314 → 702,346 | 16,716 → 14,315 |
| `faest-em-128f` | `v2q` | 9.195 → 8.756 | 3.303 → 3.112 | 681,738 → 666,474 | 17,913 → 15,772 |

For SDitH cipherpow at `v2q`, peak memory fell by 2,401 MiB but verification took 1.9% longer. Three repetitions on a shared host give little evidence of a timing change in either direction.

For native SQIsign the hidden-message runs used five proofs at each profile. At `v2` the medians were 3.789 s to prove, 0.467 s to verify and 622,506 bytes. At `v2q` they were 4.911 s, 0.532 s and 793,644 bytes. Both relations used a 32-byte message, with a 32-byte bound for the hidden one.

### Changes and checks

- **SQIsign** checks the full verifier tape over its own prime. Integer comparisons retain digit ranges and an extra low-digit congruence wherever reduction modulo the prime could hide a false equality. The public `v2q` prover uses about a tenth of its previous peak memory. A separate run proved and verified all 100 reference known-answer signatures at `v2` with a hidden message bound of 3,300 bytes. See the [native field and integer bounds](../../docs/sqisign-native-field-plan.md) and [remaining completeness restrictions](../../docs/signature-pop.md#sqisign).
- **Emulation** remains available as `sqisign-1-emulated`. It passed the full public-message checks on both profiles. The old SQIsign `v2q` run is a historical performance baseline only. Its three-word multiplier had at most 192 bits of entropy. The new fallback takes four words at `v2q` and encodes the multipliers injectively. The native path needs no such batching challenge.
- **FAEST, MQOM and SDitH** share a quadratic 32-AND AES S-box in place of the 34-AND one. The bit batch scales four adjacent weights at a time, using the existing vector code for `GF(2^128)` on supported CPUs. When all four chunks follow the same route, it first adds scalar weights by output block and then applies the four common factors. The prover reuses those weights for 64 bit planes at once. Shifted or partial routes retain the general evaluation. Tests cover all 256 S-box inputs in both profiles and compare proof bytes across evaluation paths and thread modes with the same seed.
- **MQOM** aligns tree nodes to lanes and commits each distinct lane of round keys once, with a linear check against its schedule. This saves repeated gathers at a cost of 3,648 bytes per public `v2` proof (about 1%). FAEST already had aligned round keys and shows a smaller change.

To reproduce one public run, generate fixtures as above and build `sigpop_bench` with the pinned toolchain. Use a fresh process for each configuration. For the hidden comparison use `--relation hidden --profile v2q --reps 3`.

```sh
GH_THREADS=single taskset -c 90 build/bench/sigpop_bench bench \
    --fixtures /path/to/fixtures --schemes faest-128f \
    --profile v2 --relation public --reps 5 --check
```

The remaining sections preserve the 11–13 December measurements and optimization proposals, including the previous MAYO and SQIsign implementations.

## UOV

Medians of 27 proofs on one pinned thread (`taskset -c 100`) of an AMD EPYC 9754, clang 21.1.8 from the flake, `-O3 -march=native`, 11 December 2026. The message is 32 bytes. The hidden-message relation bounds it at 32 bytes. `v2` is SHA-256 and `GF(2^128)` at a per-round target of `2^-123`. `v2q` is SHA-384 and `GF(2^256)` at `2^-251`. The proof system's parameters do not change with the signature's security level.

| Set | Parameters | Relation | Proof (B), median (range) | Prove (ms) | Verify (ms) | Key (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `uov-Ip-pkc` | `v2` | public | 20,670 (20,222–21,086) | 4.76 | 1.40 | 1.56 |
| `uov-Ip-pkc` | `v2` | hidden | 20,718 (20,174–21,358) | 5.03 | 1.47 | 1.56 |
| `uov-Ip-pkc` | `v2q` | public | 52,848 (51,792–53,904) | 8.79 | 2.19 | 2.76 |
| `uov-Ip-pkc` | `v2q` | hidden | 52,720 (52,096–53,536) | 9.56 | 2.32 | 2.74 |
| `uov-Is-pkc` | `v2` | public | 20,382 (19,774–20,606) | 4.44 | 1.42 | 3.60 |
| `uov-Is-pkc` | `v2` | hidden | 20,382 (19,806–20,638) | 4.72 | 1.51 | 3.61 |
| `uov-Is-pkc` | `v2q` | public | 49,776 (49,008–50,496) | 7.50 | 2.08 | 6.93 |
| `uov-Is-pkc` | `v2q` | hidden | 50,292 (49,332–51,204) | 8.60 | 2.26 | 6.92 |
| `uov-III-pkc` | `v2` | public | 25,472 (25,120–25,760) | 7.76 | 2.80 | 9.11 |
| `uov-III-pkc` | `v2` | hidden | 25,504 (25,056–25,792) | 8.22 | 2.88 | 8.49 |
| `uov-III-pkc` | `v2q` | public | 61,950 (60,462–62,430) | 13.27 | 3.93 | 11.52 |
| `uov-III-pkc` | `v2q` | hidden | 61,758 (60,990–62,622) | 14.09 | 4.08 | 11.36 |
| `uov-V-pkc` | `v2` | public | 28,160 (27,520–28,576) | 12.71 | 5.00 | 21.59 |
| `uov-V-pkc` | `v2` | hidden | 28,576 (28,160–28,960) | 12.60 | 5.02 | 21.59 |
| `uov-V-pkc` | `v2q` | public | 65,116 (64,348–65,500) | 18.45 | 6.04 | 28.73 |
| `uov-V-pkc` | `v2q` | hidden | 65,806 (65,182–66,814) | 18.42 | 6.15 | 28.71 |

Compiling a UOV program takes 0.14–0.80 s once per parameter set and relation. On an Apple M2 Pro the `uov-Ip-pkc` `v2` proofs take 2.5 ms to produce and 1.0 ms to verify.

## MAYO

The same machine, build and protocol as UOV, 12 December 2026 (the `uov-Ip-pkc` control took 4.76 ms in the same run). Key (ms) is the packing of the public matrices, once per key.

| Set | Parameters | Relation | Proof (B), median (range) | Prove (ms) | Verify (ms) | Key (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `mayo-1` | `v2` | public | 54,612 (54,164–54,932) | 104.6 | 31.9 | 47.6 |
| `mayo-1` | `v2` | hidden | 54,740 (54,164–55,092) | 106.4 | 32.4 | 47.3 |
| `mayo-1` | `v2q` | public | 121,876 (120,772–122,836) | 190.0 | 49.7 | 70.7 |
| `mayo-1` | `v2q` | hidden | 120,820 (120,052–122,020) | 194.3 | 50.6 | 70.5 |
| `mayo-2` | `v2` | public | 46,738 (46,418–47,122) | 60.0 | 17.2 | 6.5 |
| `mayo-2` | `v2` | hidden | 47,332 (46,788–47,908) | 60.3 | 17.3 | 6.5 |
| `mayo-2` | `v2q` | public | 100,208 (99,248–100,832) | 94.6 | 28.4 | 6.1 |
| `mayo-2` | `v2q` | hidden | 100,096 (99,376–100,960) | 97.0 | 28.9 | 6.2 |
| `mayo-3` | `v2` | public | 68,292 (67,940–68,836) | 252.2 | 68.2 | 218.9 |
| `mayo-3` | `v2` | hidden | 70,022 (69,414–70,438) | 253.5 | 68.4 | 215.2 |
| `mayo-3` | `v2q` | public | 147,240 (146,376–148,104) | 318.9 | 89.8 | 160.1 |
| `mayo-3` | `v2q` | hidden | 146,694 (145,782–148,134) | 326.6 | 91.0 | 162.8 |
| `mayo-5` | `v2` | public | 85,062 (84,550–85,414) | 547.6 | 145.3 | 681.7 |
| `mayo-5` | `v2` | hidden | 84,758 (84,214–85,078) | 512.4 | 146.4 | 680.6 |
| `mayo-5` | `v2q` | public | 180,774 (179,526–181,926) | 715.7 | 192.1 | 531.3 |
| `mayo-5` | `v2q` | hidden | 180,582 (179,526–181,350) | 715.7 | 192.5 | 528.4 |

The AES-128 stream of the map Λ runs bit-sliced in the Keccak batch (`sigpop/aes_lanes.h`). With the earlier cell encoding (`sigpop/aes.h`: the S-box's input and inverse as `GF(2^16)` cells, linked to bits in the GKR circuit) the same sets took 184.3 ms (`mayo-1`), 121.3 ms (`mayo-2`), 374.2 ms (`mayo-3`) and 720.1 ms (`mayo-5`) to prove at `v2`, and 64.8, 38.8, 140.3 and 287.7 ms to verify, with proofs about 3 KB smaller. Compiling a MAYO program takes 3 to 10 s once per parameter set and relation. On an Apple M2 Pro the `v2` proofs take 29 ms (`mayo-2`) and 55 ms (`mayo-1`) to produce and 9 ms and 15 ms to verify.

## SNOVA

The same machine, build and protocol, 12 December 2026. Key (ms) is the packing of the public matrices, once per key. SNOVA's reference `randombytes` is the NIST DRBG, which the fixture harness does not seed, so its fixtures are the same on every run.

| Set | Parameters | Relation | Proof (B), median (range) | Prove (ms) | Verify (ms) | Key (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `snova-I-B` | `v2` | public | 31,264 (30,752–31,584) | 22.8 | 9.1 | 133 |
| `snova-I-B` | `v2` | hidden | 32,130 (31,778–32,482) | 24.0 | 9.5 | 134 |
| `snova-I-B` | `v2q` | public | 77,166 (76,302–77,982) | 36.0 | 11.9 | 188 |
| `snova-I-B` | `v2q` | hidden | 78,028 (77,068–78,364) | 36.8 | 12.4 | 180 |
| `snova-I-K` | `v2` | public | 34,898 (34,226–35,218) | 37.2 | 15.8 | 256 |
| `snova-I-K` | `v2` | hidden | 36,018 (35,602–36,338) | 38.4 | 16.1 | 256 |
| `snova-I-K` | `v2q` | public | 85,264 (84,640–86,512) | 55.1 | 20.3 | 354 |
| `snova-I-K` | `v2q` | hidden | 85,744 (85,024–86,992) | 56.1 | 20.8 | 357 |
| `snova-I-S` | `v2` | public | 27,984 (27,472–28,464) | 13.8 | 5.0 | 57 |
| `snova-I-S` | `v2` | hidden | 28,944 (28,656–29,328) | 14.8 | 5.4 | 57 |
| `snova-I-S` | `v2q` | public | 69,388 (68,572–70,204) | 23.4 | 6.8 | 74 |
| `snova-I-S` | `v2q` | hidden | 71,148 (70,236–72,012) | 25.7 | 7.4 | 82 |
| `snova-I-B-aes` | `v2` | public | 31,232 (30,464–31,712) | 22.9 | 9.1 | 120 |
| `snova-I-B-aes` | `v2` | hidden | 32,226 (31,810–32,610) | 24.1 | 9.5 | 133 |
| `snova-III-B` | `v2` | public | 39,252 (38,772–39,508) | 48.8 | 21.3 | 462 |
| `snova-III-B` | `v2` | hidden | 39,218 (38,770–39,570) | 50.6 | 21.8 | 463 |
| `snova-III-B` | `v2q` | public | 85,408 (84,496–86,272) | 55.6 | 20.6 | 470 |
| `snova-III-B` | `v2q` | hidden | 85,552 (84,784–86,320) | 56.8 | 21.1 | 470 |
| `snova-V-B` | `v2` | public | 46,116 (45,732–46,532) | 95.2 | 44.5 | 1,310 |
| `snova-V-B` | `v2` | hidden | 46,660 (46,020–47,044) | 96.5 | 45.5 | 1,305 |
| `snova-V-B` | `v2q` | public | 106,164 (105,108–107,028) | 118.1 | 48.8 | 2,323 |
| `snova-V-B` | `v2q` | hidden | 106,644 (105,684–107,412) | 121.2 | 49.4 | 2,317 |

On an Apple M2 Pro the `snova-I-B` `v2` proofs take 13 ms to produce and 3.7 ms to verify.

## QR-UOV

The same machine, build and protocol, 12 December 2026. Another user's compilation ran on the machine during these runs (load average 56 to 139 of 256 threads). A control run of `uov-Ip-pkc` at the same time took 5.02 ms to prove, against 4.76 ms on the idle machine, so read these times as up to about 5% high. `qruov-1-l3-aes-rej` is the same parameter set on a signature whose hash stream exercises rejection sampling.

| Set | Parameters | Relation | Proof (B), median (range) | Prove (ms) | Verify (ms) | Key (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `qruov-1-l3-aes` | `v2` | public | 75,110 (74,630–75,686) | 41.9 | 15.2 | 12.0 |
| `qruov-1-l3-aes` | `v2` | hidden | 77,126 (76,358–77,542) | 43.6 | 15.7 | 12.0 |
| `qruov-1-l3-aes` | `v2q` | public | 166,076 (164,684–167,516) | 75.7 | 25.4 | 13.5 |
| `qruov-1-l3-aes` | `v2q` | hidden | 168,888 (167,448–170,136) | 78.4 | 26.1 | 12.6 |
| `qruov-1-l3-aes-rej` | `v2` | public | 75,046 (74,150–75,654) | 41.9 | 15.3 | 12.0 |
| `qruov-1-l3-aes-rej` | `v2` | hidden | 77,062 (76,646–77,798) | 43.5 | 15.7 | 11.9 |
| `qruov-1-l3-shake` | `v2` | public | 75,174 (74,438–75,526) | 41.8 | 15.2 | 12.7 |
| `qruov-1-l3-shake` | `v2` | hidden | 77,094 (76,326–77,606) | 43.4 | 15.6 | 12.6 |
| `qruov-1-l10-aes` | `v2` | public | 103,206 (102,470–103,686) | 197.1 | 84.6 | 182 |
| `qruov-1-l10-aes` | `v2` | hidden | 104,902 (104,230–105,254) | 198.6 | 85.0 | 183 |
| `qruov-1-l10-aes` | `v2q` | public | 223,636 (221,956–224,452) | 332.9 | 143.1 | 189 |
| `qruov-1-l10-aes` | `v2q` | hidden | 226,432 (225,280–227,632) | 334.7 | 143.3 | 190 |
| `qruov-3-l3-aes` | `v2` | public | 96,902 (96,102–97,574) | 91.8 | 37.1 | 61.5 |
| `qruov-3-l3-aes` | `v2` | hidden | 99,126 (98,358–99,958) | 92.8 | 37.3 | 61.5 |
| `qruov-3-l3-aes` | `v2q` | public | 203,360 (201,584–204,608) | 159.2 | 60.7 | 68.1 |
| `qruov-3-l3-aes` | `v2q` | hidden | 207,364 (206,260–208,564) | 161.0 | 61.2 | 66.0 |
| `qruov-5-l3-aes` | `v2` | public | 117,190 (116,166–117,638) | 187.2 | 81.7 | 147 |
| `qruov-5-l3-aes` | `v2` | hidden | 118,566 (117,510–119,078) | 188.6 | 82.0 | 148 |
| `qruov-5-l3-aes` | `v2q` | public | 238,826 (237,242–240,698) | 317.7 | 132.5 | 161 |
| `qruov-5-l3-aes` | `v2q` | hidden | 240,746 (239,450–241,994) | 319.4 | 133.2 | 161 |

On an Apple M2 Pro the `qruov-1-l3-aes` `v2` proofs take 25 ms to produce and 9.3 ms to verify.

## HQC-KEM

Knowledge of the plaintext of a ciphertext (`lib/gordiehowe/examples/hqc/hqc.h`), against the HQC reference implementation `v5.1.0` (commit `06567ccb`, which `fetch.sh` checks out). The fixture's "public key" is the encapsulation key followed by the ciphertext, its "message" the shared key and its "signature" the plaintext. `public` states the shared key and `hidden` keeps it private. `gen_kem_fixture.c` builds on x86-64 only, because the reference includes x86 intrinsics headers. The same machine, build and protocol, 12 December 2026, idle (the `uov-Ip-pkc` control took 4.77 ms).

| Set | Parameters | `K` | Proof (B), median (range) | Prove (ms) | Verify (ms) |
| --- | --- | --- | ---: | ---: | ---: |
| `hqc-1` | `v2` | public | 76,034 (75,458–76,674) | 47.0 | 14.3 |
| `hqc-1` | `v2` | hidden | 76,162 (74,946–76,578) | 46.8 | 14.2 |
| `hqc-1` | `v2q` | public | 168,232 (166,216–169,624) | 97.9 | 29.6 |
| `hqc-1` | `v2q` | hidden | 167,848 (166,600–168,664) | 97.8 | 29.5 |
| `hqc-3` | `v2` | public | 87,572 (87,028–87,892) | 79.8 | 24.7 |
| `hqc-3` | `v2` | hidden | 87,700 (86,868–88,116) | 80.0 | 24.6 |
| `hqc-3` | `v2q` | public | 189,656 (188,312–190,472) | 166.2 | 52.1 |
| `hqc-3` | `v2q` | hidden | 189,608 (188,696–190,904) | 165.0 | 51.2 |
| `hqc-5` | `v2` | public | 96,660 (96,148–97,236) | 120.2 | 37.9 |
| `hqc-5` | `v2` | hidden | 96,660 (95,860–97,588) | 120.0 | 37.9 |
| `hqc-5` | `v2q` | public | 208,114 (206,962–209,074) | 269.1 | 94.6 |
| `hqc-5` | `v2q` | hidden | 207,874 (206,722–208,690) | 262.4 | 94.5 |

The binary domain's per-round target is `2^-111` (HQC-1), `2^-110` (HQC-3) and `2^-109.5` (HQC-5) at `v2` and 128 bits higher at `v2q`; `docs/signature-pop.md` explains why. On an Apple M2 Pro the `hqc-1` `v2` proof takes 26 ms to produce and 9 ms to verify. Before the sampler's pairwise equality flags were replaced by one product per position it took 52 ms and 14 ms, with a 101 KB proof.

## The four large systems

FAEST, MQOM, SDitH and SQIsign replay a verifier that itself checks a proof: a few million AES S-boxes, or 150 thousand multiplications in a 326-bit field.

**Protocol.** One process per set (both relations), one pinned thread or four pinned threads, medians of 9 proofs after one warm-up, 13 December 2026, on two idle machines of the same model (AMD EPYC 9754, load average 1 to 4): `icom` for `v2`, `yaesu` for `v2q`. The negative cases were run on the same sources in separate runs and passed for every set at both parameter sets. Proof sizes are medians and vary by a few hundred bytes with the random queries. One process per set matters: a system measured after a larger one in the same process inherits its heap and runs faster.

**Memory is measured per phase.** The process's high-water mark covers its whole life, compilation included, so the harness returns freed heap to the system and restarts the kernel's mark before each phase (`bench.h`'s `Resident`). The columns:

- **Source system**: what building the uncompiled system added. The harness keeps it to build statements and witnesses. A prover that holds only the compiled system would not need it.
- **Compile peak**: the peak while building and compiling.
- **Loaded**: resident with the system loaded and nothing running: the compiled system plus the source system.
- **Proof peak**, **verification peak**: the peak over one proof or one verification, the loaded system included.

For the three AES systems compiling and proving peak at about the same size, and most of a proof's peak is the loaded system: a FAEST-EM-128f proof adds 2.4 GB to 11.5 GB loaded. For SQIsign compiling peaks at 1.6 times the proof's peak (15.6 GB against 9.9 GB at `v2`). The small systems need tens to hundreds of MB in every phase.

| Set | Parameters | Source system | Compile peak | Loaded | Proof peak | Verification peak |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `faest-em-128f` | `v2` | 1.4 GB | 14.3 GB | 11.5 GB | 13.9 GB | 13.5 GB |
| `faest-em-128f` | `v2q` | 1.4 GB | 15.0 GB | 13.8 GB | 17.7 GB | 16.9 GB |
| `faest-128f` | `v2` | 2.1 GB | 21.5 GB | 17.1 GB | 20.7 GB | 20.1 GB |
| `faest-128f` | `v2q` | 2.1 GB | 22.5 GB | 20.6 GB | 27.5 GB | 26.3 GB |
| `mqom-L1-gf16-fast-ct` | `v2` | 1.9 GB | 15.2 GB | 11.7 GB | 13.9 GB | 13.9 GB |
| `mqom-L1-gf16-fast-ct` | `v2q` | 1.9 GB | 14.2 GB | 14.2 GB | 18.5 GB | 17.7 GB |
| `sdith-cat1-fast-cipherpow` | `v2` | 2.4 GB | 11.0 GB | 9.5 GB | 11.8 GB | 11.6 GB |
| `sdith-cat1-fast-cipherpow` | `v2q` | 2.4 GB | 11.6 GB | 11.8 GB | 16.3 GB | 15.6 GB |
| `sdith-cat1-fast` | `v2` | 2.4 GB | 11.4 GB | 9.6 GB | 12.1 GB | 11.8 GB |
| `sdith-cat1-fast` | `v2q` | 2.5 GB | 12.0 GB | 12.1 GB | 16.8 GB | 15.8 GB |
| `sqisign-1` | `v2` | 234 MB | 19.1 GB | 9.5 GB | 13.2 GB | 11.7 GB |
| `sqisign-1` | `v2q` | 238 MB | 23.5 GB | 11.5 GB | 18.7 GB | 15.4 GB |

**Malloc keeps freed memory.** By default glibc's malloc maps a large block on its own and unmaps it when freed, so a prover that allocates gigabytes per proof faults every page in again on the next one. `sigpop_bench` sets `M_MMAP_MAX = 0` and a large trim threshold (`bench.h`'s `retain_freed_memory`), and every number in this section except the table below was measured that way. The table compares the two at `v2`, one thread, public message. The default-malloc runs were on `yaesu`, the others on `icom`. A same-machine pair on `sdith-cat1-fast-cipherpow` gave 6.82 s and 3.00 s against 5.15 s and 1.40 s. The small systems are unaffected (`uov-Ip-pkc` 4.78 ms, `mayo-2` 59.8 ms, `hqc-1` 46.7 ms either way), and so is SQIsign.

| Set | Prove, default (s) | Prove, kept (s) | Verify, default (s) | Verify, kept (s) | Proof peak, default | Proof peak, kept |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `faest-em-128f` | 6.18 | 5.11 | 2.61 | 1.49 | 13.1 GB | 13.9 GB |
| `faest-128f` | 10.21 | 8.06 | 4.24 | 2.29 | 20.2 GB | 20.7 GB |
| `mqom-L1-gf16-fast-ct` | 8.88 | 7.53 | 3.83 | 2.77 | 13.2 GB | 13.9 GB |
| `sdith-cat1-fast-cipherpow` | 6.84 | 5.48 | 2.99 | 1.72 | 11.4 GB | 11.8 GB |
| `sdith-cat1-fast` | 7.28 | 6.06 | 3.26 | 2.03 | 11.8 GB | 12.1 GB |
| `sqisign-1` | 7.79 | 7.79 | 1.49 | 1.49 | 9.6 GB | 9.9 GB |

### FAEST

FAEST v3, both 128f sets (`lib/gordiehowe/examples/faest/`).

| Set | Parameters | Message | Proof (B) | Prove, 1 thread (s) | Verify, 1 thread (s) | Prove, 4 threads (s) | Verify, 4 threads (s) | Build + compile (s) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `faest-em-128f` | `v2` | public | 341,064 | 5.11 | 1.49 | 1.97 | 0.87 | 78 + 175 |
| `faest-em-128f` | `v2` | hidden | 340,904 | 5.16 | 1.50 | 1.98 | 0.88 | 79 + 170 |
| `faest-em-128f` | `v2q` | public | 682,410 | 8.83 | 3.26 | | | 79 + 183 |
| `faest-em-128f` | `v2q` | hidden | 682,458 | 8.71 | 3.06 | | | 80 + 179 |
| `faest-128f` | `v2` | public | 424,424 | 8.06 | 2.29 | 3.17 | 1.56 | 116 + 273 |
| `faest-128f` | `v2` | hidden | 424,392 | 7.99 | 2.29 | 3.20 | 1.60 | 118 + 243 |
| `faest-128f` | `v2q` | public | 863,680 | 14.06 | 5.18 | | | 117 + 269 |
| `faest-128f` | `v2q` | hidden | 863,728 | 13.90 | 5.62 | | | 119 + 254 |

FAEST-EM-128f has 3.87 million S-boxes. Its AES runs bit-sliced in the Keccak batch (`sigpop/aes_lanes.h`), which leaves 0.58 million terms in the GKR circuit. The first version ran AES on `GF(2^16)` cells tied to bits in the circuit (`faest/aes_keys.h`, 86 million terms). With default malloc and next to other jobs it measured 15.3 s to prove and 5.27 s to verify at `v2` with a 371,912-byte proof for `faest-em-128f`, and 22.9 s, 6.17 s and 467,784 bytes for `faest-128f`. Its whole process peaked at 53.8 GB and 87.8 GB.

### MQOM

`MQOM3-L1-gf16-fast-ct` (`lib/gordiehowe/examples/mqom/`).

| Set | Parameters | Message | Proof (B) | Prove, 1 thread (s) | Verify, 1 thread (s) | Prove, 4 threads (s) | Verify, 4 threads (s) | Build + compile (s) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `mqom-L1-gf16-fast-ct` | `v2` | public | 354,616 | 7.53 | 2.77 | 3.84 | 1.72 | 87 + 163 |
| `mqom-L1-gf16-fast-ct` | `v2` | hidden | 354,488 | 7.46 | 2.52 | 3.82 | 1.70 | 88 + 157 |
| `mqom-L1-gf16-fast-ct` | `v2q` | public | 720,378 | 12.01 | 4.46 | | | 88 + 178 |
| `mqom-L1-gf16-fast-ct` | `v2q` | hidden | 720,042 | 12.03 | 4.48 | | | 89 + 175 |

The system has 4.18 million S-boxes and 912 SHAKE128 permutations, with AES bit-sliced as in FAEST. The first version ran AES on `GF(2^16)` cells alone (`mqom/aes_cells.h`) and measured, with default malloc, 16.1 s to prove and 5.42 s to verify at `v2` with a 546,952-byte proof, and a whole-process peak of 30.7 GB. The `-partialR` entries of `sigpop_bench` prove only the first `R` of 17 repetitions without the final hash. They measure the compiler's scaling and are not proofs of possession.

### SDitH

SD-in-the-Head 3, the two level-1 fast sets (`lib/gordiehowe/examples/sdith/`).

| Set | Parameters | Message | Proof (B) | Prove, 1 thread (s) | Verify, 1 thread (s) | Prove, 4 threads (s) | Verify, 4 threads (s) | Build + compile (s) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `sdith-cat1-fast-cipherpow` | `v2` | public | 359,832 | 5.48 | 1.72 | 1.91 | 1.26 | 91 + 102 |
| `sdith-cat1-fast-cipherpow` | `v2` | hidden | 359,864 | 5.55 | 1.72 | 1.91 | 0.99 | 92 + 95 |
| `sdith-cat1-fast-cipherpow` | `v2q` | public | 722,842 | 9.22 | 3.67 | | | 93 + 110 |
| `sdith-cat1-fast-cipherpow` | `v2q` | hidden | 722,458 | 9.21 | 3.32 | | | 94 + 105 |
| `sdith-cat1-fast` | `v2` | public | 370,072 | 6.06 | 2.03 | 2.05 | 1.06 | 96 + 105 |
| `sdith-cat1-fast` | `v2` | hidden | 370,008 | 5.85 | 2.03 | 2.03 | 1.13 | 97 + 99 |
| `sdith-cat1-fast` | `v2q` | public | 744,778 | 10.00 | 4.00 | | | 98 + 113 |
| `sdith-cat1-fast` | `v2q` | hidden | 744,730 | 9.77 | 3.27 | | | 99 + 109 |

`sdith-cat1-fast` has 4.98 million S-boxes (203 million instances of the bit batch) and a GKR circuit of 0.5 million terms. The bit-sliced AES gadget that FAEST, MQOM and MAYO now use was written for it.

### SQIsign

The round-3 level-1 set (`lib/gordiehowe/examples/sqisign/`).

| Set | Parameters | Message | Proof (B) | Prove, 1 thread (s) | Verify, 1 thread (s) | Prove, 4 threads (s) | Verify, 4 threads (s) | Build + compile (s) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `sqisign-1` | `v2` | public | 2,829,768 | 8.87 | 1.88 | | | 2 + 102 |
| `sqisign-1` | `v2` | hidden | 2,830,502 | 8.86 | 1.89 | | | 2 + 96 |
| `sqisign-1` | `v2q` | public | 3,341,468 | 21.83 | 5.78 | | | 2 + 125 |
| `sqisign-1` | `v2q` | hidden | 3,343,944 | 22.35 | 5.73 | | | 2 + 116 |

These rows are from a later run than the rest of this section (13 December, the same machine, `icom` for both parameter sets, 9 proofs with the negative cases), after two changes:

- the carries' one-sided range check: 3.67 MB of late values down to 2.30 MB;
- the second draw of `rho`, which restores the `2^-123` and `2^-251` targets for the polynomial identity check. The separate multiplier issue is discussed [above](#changes-and-checks).

Four threads were not re-measured. Before the changes the set took 7.79 s and 1.49 s at `v2` with a 4,217,512-byte proof, and 4.17 s and 0.58 s with four threads. In one build, one-sided carries alone take 5% off both times, and the second draw then adds 19% to proving and 33% to verification.

Of the 2.83 MB, 2.30 MB are late values: the group identities' quotients and carries and the carries' range digits, drawn after the multipliers and sent masked in the proof. `sqisign_bench mul` measures the emulated multiplication alone: 43 microseconds to prove and about 9 to verify per multiplication at `v2` in groups of 256, 110 and 31 at `v2q`.

## Why the four large systems are slow

**Protocol.** One profiled process per set on `icom`, 13 December 2026, `v2`, public message, one thread, malloc keeping freed memory. The phase timers and the proof-size breakdown (`--diagnostics profile,proof_bytes`) are those of the second proof, and `perf record` sampled the proving and verification phases only. The SQIsign profile predates its one-sided carries and second draw of `rho`, when its proof was 4.22 MB. [Those two changes are measured in its section.](#sqisign)

**The prover's cost per committed value is the same on both sides of the gap.** Nothing in the prover gets slower per unit as a system grows. The four systems are about a hundred times larger than the others. The `mayo-2` row is from its compile report and its benchmark.

| Set | Committed coordinates | GKR terms | Prove (ms) | Prove per committed coordinate (µs) |
| --- | ---: | ---: | ---: | ---: |
| `mayo-2` | 0.13 M | 0.005 M | 60 | 0.47 |
| `faest-em-128f` | 11.93 M | 0.58 M | 5,267 | 0.44 |
| `mqom-L1-gf16-fast-ct` | 13.75 M | 0.26 M | 7,983 | 0.58 |
| `sdith-cat1-fast-cipherpow` | 14.06 M | 0.52 M | 5,698 | 0.41 |
| `sqisign-1` | 4.17 M | 64.6 M | 7,387 | 1.77 |

**The size comes from the verifiers being replayed.**

- **FAEST, MQOM and SDitH.** Their signatures are themselves proofs, and their verifiers re-derive the commitments of every opened party from a seed tree: 3.9, 4.2 and 5.0 million AES S-boxes, each 34 committed AND outputs in the bit batch.
- **SQIsign.** Its verifier is 158 thousand constraints over a 326-bit field emulated in 14-bit digits. Range-checking the 3.7 million digits by lookup is most of the 64.6 million GKR terms.

A holder cannot replace the replay with a proof of knowledge of the signing key, because it does not have the key. The sets proved are already those with the fewest cipher calls, and the small-signature sets have 5 to 10 times more. So most of the gap to the quadratic-map schemes is inherent to these verifiers, and what can change is the constant (and, for SQIsign, the field). No prior work on proving these verifiers was found ([Techniques](../../docs/signature-pop.md#techniques-from-the-literature)), so "inherent" is a reading of these measurements, not a cited result.

### FAEST, MQOM and SDitH

Milliseconds per phase:

| Phase | `faest-em-128f` | `mqom-L1-gf16-fast-ct` | `sdith-cat1-fast-cipherpow` |
| --- | ---: | ---: | ---: |
| Witness | 170 | 389 | 138 |
| Commitment: Reed-Solomon encoding | 599 | 655 | 667 |
| Commitment: Merkle tree and packing | 352 | 389 | 398 |
| Low-degree test | 91 | 101 | 103 |
| Batch sumcheck | 2,759 | 4,776 | 2,668 |
| — of which forms evaluation | 973 | 1,730 | 771 |
| — of which bit-phase tables | 817 | 1,551 | 753 |
| GKR | 477 | 651 | 763 |
| Packing stages and the rest | 817 | 1,021 | 961 |
| **Proof** | **5,267** | **7,983** | **5,698** |
| Verification: forms evaluation | 974 | 1,744 | 770 |
| Verification: GKR | 138 | 398 | 160 |
| Verification: the rest | 392 | 706 | 578 |
| **Verification** | **1,504** | **2,848** | **1,508** |

The CPU profile agrees. `BitViewMap::run_steps` takes 21%, 28% and 13% of the samples, `bit_phase_tables` 6 to 10%, the Reed-Solomon FFT 5 to 7% and SHA-256 about 2%.

What would make them faster, most promising first. None of these gains has been measured.

1. **Forms evaluation.**
   - *Where the time goes.* It is 65%, 61% and 51% of verification and 14 to 22% of proving. For each of 2.68, 2.87 and 3.01 million lanes, it interprets the step list of the lane's template (`compiler/view_map.h`, `run_steps`). The predicates come from only 141, 244 and 89 templates, so lanes of one template run the same steps.
   - *Why it is slow.* It runs with one weight per entry (`run_steps<1>`), so every product is a scalar `GF(2^128)` multiplication. `view_map.h` already has a four-wide VPCLMULQDQ product (`gf2_128_mul_x4`), used only with four or more twists, and the benchmark CPUs have the instruction.
   - *Fix.* Evaluate four lanes of one template side by side, so the steps are dispatched once per four lanes and the products take the vector path. The bit-phase tables, the prover's other batch hot spot, may admit the same treatment; that has not been examined.
   - *Limit.* The phase stays linear in the commitment. A Ligero verifier forms a random combination of the linear constraints across every committed coordinate (Ames, Hazay, Ishai and Venkitasubramaniam, "Ligero", CCS 2017), so only the constant can fall.
2. **MQOM's key layout.**
   - *Symptom.* MQOM takes 0.61 µs per lane in forms evaluation against FAEST's 0.36.
   - *Likely cause.* FAEST puts each AES key's schedule on the same lanes as that key's blocks. MQOM computes each schedule on lanes of its own and gathers the round keys onto the blocks' lanes (the `aes` lambda's `reindex` in `mqom/mqom.h`). Its blocks' predicates therefore read words on other lanes, which shows as 244 templates against 141 and 8,209 aliased view words against 416.
   - *Fix.* Put each key's blocks on its schedule's lanes, as FAEST does. At FAEST's rate per lane, forms evaluation would take about 1.0 s rather than 1.7 s in both proving and verification. The bit-phase tables (1.55 s against FAEST's 0.82 s) may follow.
3. **Fewer committed bits per S-box.**
   - *What it would cut.* The commitment (about 1 s), the low-degree test, forms evaluation and memory all scale with the committed coordinates.
   - *The obstacle.* The S-box commits its 34 AND outputs because the batch's kernel `x y + z` has degree 2. FAEST v2 commits four bits for every second S-box by a norm argument of degree 3 (Baum et al., "Shorter, Tighter, FAESTer", CRYPTO 2025). Here that needs a batch kernel of degree 3, a change to the proof system.
   - *Ruled out.* The encodings on `GF(2^16)` cells that were measured first are slower (`sigpop/aes.h`, `mqom/aes_cells.h`, `faest/aes_keys.h`).
4. **Memory.** The loaded compiled system is 9.5 to 11.7 GB at `v2`, most of a proof's peak. What it consists of has not been profiled. A heap profile of the loaded system is the first step.
5. **Threads.** Four threads speed proving up 2.0 to 3.0 times but verification only 1.4 to 1.9 times. Where the verifier's serial part lies has not been profiled.

### SQIsign

These are the numbers from before the two changes.

| Phase | Time (ms) |
| --- | ---: |
| Commitment (Reed-Solomon encoding 821) | 1,037 |
| Low-degree test | 161 |
| Late values: computing and masking them | 2,039 |
| GKR: sumcheck | 2,830 |
| GKR: evaluating the layers | 903 |
| GKR: the rest | 78 |
| The rest | 339 |
| **Proof** | **7,387** |
| Verification: GKR | 1,345 |
| **Verification** | **1,494** |

- **CPU profile.** The GKR sumcheck's routines (`SingleHand::pass`, `monomials`, `combine`, `fold`, `round_sums`) take 41% of the samples, the range checks' counting (`count_block`) 11%, the layer evaluation (`eval_quad`) 8%, computing the late values (`late_advice`) 6% and the Goldilocks FFT 4.5%.
- **Proof size.** Late values were 3.67 MB of the 4.22 MB proof; they are 2.30 MB of 2.83 MB now.

**Where the time goes.** It goes into the emulation, in two places:

- **The GKR circuit.** Its 64.6 million terms in 24 layers are mostly the lookup argument behind the digits' range checks. The GKR verifier evaluates the circuit's wiring, so its 1.35 s is also linear in the terms.
- **The late values.** These are the quotients, carries and carry digits of the group identities. Every one is a field element in the proof.

What would make it faster:

1. **A native `F_{p^2}` domain.** It removes the digits, their lookups and most of the late values. [`docs/sqisign-native-field-plan.md`](../../docs/sqisign-native-field-plan.md) is the design. The [14 December implementation](#performance-changes-on-14-december) uses the base field for the proof and the quadratic extension only for the FFT.
2. **Committing the late values.** A second commitment round would replace the 2.30 MB of late values sent in the clear by an estimated few hundred KB. It changes the proof system and its formalization, and helps every system with challenge-dependent values.
3. **A "semantic" biscalar multiplication.** The implementing agent estimated it at about 30 thousand fewer constraints and 1.5 s less proving. It needs a soundness argument first.

## Every set, one protocol

The same runs and protocol as the section above, for every set: one process per set, 9 proofs, malloc keeping freed memory, `icom` for `v2` and `yaesu` for `v2q`. For HQC, "message" reads "shared key". The SQIsign rows are from the later run described in its section, on `icom` for both parameter sets. The times of the small sets agree with the 27-proof tables in their own sections to within 1%, except QR-UOV's, whose own table was taken under load and reads 1 to 3% high.

`v2`:

| Set | Message | Proof (B) | Prove, 1 thread (ms) | Verify, 1 thread (ms) | Prove, 4 threads (ms) | Verify, 4 threads (ms) | Proof peak memory |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `uov-Ip-pkc` | public | 20,606 | 4.79 | 1.40 | 2.93 | 1.34 | 26 MB |
| `uov-Ip-pkc` | hidden | 20,814 | 5.05 | 1.48 | 3.02 | 1.35 | 27 MB |
| `uov-Is-pkc` | public | 20,190 | 4.47 | 1.42 | 2.78 | 1.36 | 26 MB |
| `uov-Is-pkc` | hidden | 20,382 | 4.77 | 1.51 | 2.85 | 1.40 | 27 MB |
| `mayo-1` | public | 54,548 | 103.9 | 31.6 | 55.0 | 22.1 | 407 MB |
| `mayo-1` | hidden | 54,900 | 105.7 | 32.2 | 55.8 | 22.6 | 400 MB |
| `mayo-2` | public | 46,674 | 59.8 | 16.9 | 28.6 | 9.53 | 244 MB |
| `mayo-2` | hidden | 47,268 | 60.3 | 17.2 | 29.1 | 9.94 | 248 MB |
| `snova-I-B` | public | 31,296 | 22.9 | 9.10 | 13.3 | 8.82 | 65 MB |
| `snova-I-B` | hidden | 32,290 | 24.2 | 9.53 | 14.0 | 9.13 | 68 MB |
| `snova-I-K` | public | 34,898 | 37.1 | 15.7 | 22.1 | 15.4 | 95 MB |
| `snova-I-K` | hidden | 35,954 | 38.0 | 15.8 | 22.3 | 15.3 | 99 MB |
| `snova-I-S` | public | 28,176 | 13.8 | 5.08 | 7.97 | 4.89 | 43 MB |
| `snova-I-S` | hidden | 28,976 | 14.9 | 5.41 | 8.45 | 5.09 | 48 MB |
| `qruov-1-l3-aes` | public | 74,982 | 40.6 | 14.7 | 20.9 | 12.6 | 79 MB |
| `qruov-1-l3-aes` | hidden | 77,062 | 42.3 | 15.1 | 21.0 | 12.6 | 82 MB |
| `qruov-1-l10-aes` | public | 103,078 | 194.8 | 83.9 | 112.8 | 80.1 | 264 MB |
| `qruov-1-l10-aes` | hidden | 104,966 | 196.6 | 84.3 | 113.5 | 79.9 | 267 MB |
| `hqc-1` | public | 76,226 | 46.9 | 14.2 | 19.0 | 7.61 | 164 MB |
| `hqc-1` | hidden | 76,290 | 46.7 | 14.2 | 18.8 | 7.48 | 165 MB |
| `hqc-3` | public | 87,540 | 80.0 | 24.5 | 33.2 | 13.1 | 285 MB |
| `hqc-3` | hidden | 87,636 | 79.6 | 24.5 | 32.9 | 13.0 | 285 MB |
| `hqc-5` | public | 96,756 | 119.6 | 37.8 | 51.3 | 21.0 | 435 MB |
| `hqc-5` | hidden | 96,724 | 119.4 | 37.8 | 51.5 | 21.0 | 444 MB |
| `faest-em-128f` | public | 341,064 | 5,110 | 1,490 | 1,974 | 872.6 | 13.9 GB |
| `faest-em-128f` | hidden | 340,904 | 5,160 | 1,500 | 1,983 | 875.0 | 13.8 GB |
| `faest-128f` | public | 424,424 | 8,057 | 2,288 | 3,168 | 1,558 | 20.7 GB |
| `faest-128f` | hidden | 424,392 | 7,990 | 2,292 | 3,199 | 1,596 | 20.7 GB |
| `mqom-L1-gf16-fast-ct` | public | 354,616 | 7,532 | 2,772 | 3,837 | 1,719 | 13.9 GB |
| `mqom-L1-gf16-fast-ct` | hidden | 354,488 | 7,463 | 2,524 | 3,816 | 1,704 | 14.2 GB |
| `sdith-cat1-fast-cipherpow` | public | 359,832 | 5,481 | 1,721 | 1,911 | 1,263 | 11.8 GB |
| `sdith-cat1-fast-cipherpow` | hidden | 359,864 | 5,555 | 1,720 | 1,914 | 985.2 | 11.9 GB |
| `sdith-cat1-fast` | public | 370,072 | 6,060 | 2,034 | 2,050 | 1,062 | 12.1 GB |
| `sdith-cat1-fast` | hidden | 370,008 | 5,855 | 2,034 | 2,031 | 1,127 | 12.3 GB |
| `sqisign-1` | public | 2,829,768 | 8,872 | 1,877 | (not re-measured) | (not re-measured) | 13.2 GB |
| `sqisign-1` | hidden | 2,830,502 | 8,863 | 1,885 | (not re-measured) | (not re-measured) | 13.6 GB |

`v2q`, one thread:

| Set | Message | Proof (B) | Prove (ms) | Verify (ms) | Proof peak memory |
| --- | --- | ---: | ---: | ---: | ---: |
| `uov-Ip-pkc` | public | 52,704 | 8.80 | 2.17 | 33 MB |
| `uov-Ip-pkc` | hidden | 53,008 | 9.56 | 2.32 | 36 MB |
| `uov-Is-pkc` | public | 49,872 | 7.51 | 2.08 | 32 MB |
| `uov-Is-pkc` | hidden | 50,580 | 8.63 | 2.27 | 36 MB |
| `mayo-1` | public | 121,684 | 154.5 | 50.4 | 490 MB |
| `mayo-1` | hidden | 121,012 | 157.8 | 50.8 | 509 MB |
| `mayo-2` | public | 100,304 | 95.4 | 28.6 | 291 MB |
| `mayo-2` | hidden | 100,240 | 97.8 | 29.2 | 293 MB |
| `snova-I-B` | public | 77,214 | 36.0 | 11.9 | 87 MB |
| `snova-I-B` | hidden | 77,980 | 36.8 | 12.3 | 92 MB |
| `snova-I-K` | public | 85,696 | 55.1 | 20.3 | 128 MB |
| `snova-I-K` | hidden | 85,648 | 56.0 | 20.7 | 135 MB |
| `snova-I-S` | public | 69,436 | 23.3 | 6.80 | 59 MB |
| `snova-I-S` | hidden | 71,100 | 25.6 | 7.38 | 66 MB |
| `qruov-1-l3-aes` | public | 166,604 | 73.5 | 24.4 | 89 MB |
| `qruov-1-l3-aes` | hidden | 169,128 | 75.9 | 25.4 | 94 MB |
| `qruov-1-l10-aes` | public | 223,348 | 327.7 | 141.2 | 264 MB |
| `qruov-1-l10-aes` | hidden | 225,760 | 329.9 | 141.2 | 268 MB |
| `hqc-1` | public | 167,608 | 97.0 | 29.5 | 234 MB |
| `hqc-1` | hidden | 168,184 | 96.6 | 29.5 | 232 MB |
| `hqc-3` | public | 189,656 | 164.8 | 51.3 | 410 MB |
| `hqc-3` | hidden | 189,272 | 164.0 | 51.4 | 410 MB |
| `hqc-5` | public | 207,298 | 245.8 | 78.2 | 643 MB |
| `hqc-5` | hidden | 208,450 | 247.8 | 79.0 | 650 MB |
| `faest-em-128f` | public | 682,410 | 8,831 | 3,264 | 17.7 GB |
| `faest-em-128f` | hidden | 682,458 | 8,710 | 3,064 | 17.9 GB |
| `faest-128f` | public | 863,680 | 14,057 | 5,181 | 27.5 GB |
| `faest-128f` | hidden | 863,728 | 13,899 | 5,625 | 27.5 GB |
| `mqom-L1-gf16-fast-ct` | public | 720,378 | 12,015 | 4,455 | 18.5 GB |
| `mqom-L1-gf16-fast-ct` | hidden | 720,042 | 12,030 | 4,482 | 18.7 GB |
| `sdith-cat1-fast-cipherpow` | public | 722,842 | 9,220 | 3,675 | 16.3 GB |
| `sdith-cat1-fast-cipherpow` | hidden | 722,458 | 9,213 | 3,317 | 16.3 GB |
| `sdith-cat1-fast` | public | 744,778 | 10,005 | 3,996 | 16.8 GB |
| `sdith-cat1-fast` | hidden | 744,730 | 9,771 | 3,266 | 16.8 GB |
| `sqisign-1` | public | 3,341,468 | 21,828 | 5,779 | 18.7 GB |
| `sqisign-1` | hidden | 3,343,944 | 22,352 | 5,733 | 18.9 GB |

Memory of the small sets by phase, `v2`, one thread, public message (the columns as defined above):

| Set | Parameters | Source system | Compile peak | Loaded | Proof peak | Verification peak |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `uov-Ip-pkc` | `v2` | 2 MB | 24 MB | 26 MB | 26 MB | 26 MB |
| `uov-Is-pkc` | `v2` | 2 MB | 24 MB | 26 MB | 26 MB | 26 MB |
| `mayo-1` | `v2` | 42 MB | 397 MB | 325 MB | 407 MB | 369 MB |
| `mayo-2` | `v2` | 28 MB | 284 MB | 210 MB | 244 MB | 236 MB |
| `snova-I-B` | `v2` | 12 MB | 36 MB | 61 MB | 65 MB | 63 MB |
| `snova-I-K` | `v2` | 18 MB | 44 MB | 93 MB | 95 MB | 93 MB |
| `snova-I-S` | `v2` | 8 MB | 30 MB | 41 MB | 43 MB | 41 MB |
| `qruov-1-l3-aes` | `v2` | 4 MB | 82 MB | 73 MB | 79 MB | 76 MB |
| `qruov-1-l10-aes` | `v2` | 6 MB | 126 MB | 248 MB | 264 MB | 258 MB |
| `hqc-1` | `v2` | 16 MB | 196 MB | 134 MB | 164 MB | 153 MB |
| `hqc-3` | `v2` | 26 MB | 312 MB | 233 MB | 285 MB | 264 MB |
| `hqc-5` | `v2` | 40 MB | 471 MB | 357 MB | 435 MB | 416 MB |
