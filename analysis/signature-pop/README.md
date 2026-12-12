# Proofs of possession of the NIST additional-signature candidates

This directory holds the tooling and measurements for [the plan](../../docs/signature-pop.md): the pinned reference packages, the fixtures made from them, and the benchmark records.

## Fixtures

```sh
analysis/signature-pop/fetch.sh /path/to/refs            # download, check SHA-256, extract
analysis/signature-pop/make_fixtures.sh /path/to/refs /path/to/fixtures uov mayo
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

The same machine, build and protocol as UOV, 12 December 2026. Key (ms) is the packing of the public matrices, once per key.

| Set | Parameters | Relation | Proof (B), median (range) | Prove (ms) | Verify (ms) | Key (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `mayo-1` | `v2` | public | 51,668 (51,092–52,052) | 184.3 | 64.8 | 44.4 |
| `mayo-1` | `v2` | hidden | 51,268 (50,756–51,524) | 186.1 | 65.1 | 44.1 |
| `mayo-1` | `v2q` | public | 113,984 (113,168–114,416) | 322.6 | 110.5 | 47.2 |
| `mayo-1` | `v2q` | hidden | 115,156 (113,764–115,732) | 329.2 | 110.8 | 47.7 |
| `mayo-2` | `v2` | public | 43,858 (43,346–44,114) | 121.3 | 38.8 | 6.3 |
| `mayo-2` | `v2` | hidden | 43,858 (43,442–44,146) | 122.1 | 39.1 | 6.4 |
| `mayo-2` | `v2q` | public | 95,584 (95,056–96,304) | 221.7 | 70.6 | 5.8 |
| `mayo-2` | `v2q` | hidden | 94,958 (93,758–95,966) | 225.3 | 71.0 | 5.8 |
| `mayo-3` | `v2` | public | 64,692 (64,340–65,108) | 374.2 | 140.3 | 163.7 |
| `mayo-3` | `v2` | hidden | 64,500 (63,892–64,916) | 375.6 | 140.9 | 165.2 |
| `mayo-3` | `v2q` | public | 137,912 (136,472–138,632) | 591.7 | 209.1 | 132.9 |
| `mayo-3` | `v2q` | hidden | 138,276 (137,268–139,188) | 596.9 | 210.1 | 110.8 |
| `mayo-5` | `v2` | public | 79,942 (79,494–80,486) | 720.1 | 287.7 | 553.1 |
| `mayo-5` | `v2` | hidden | 80,678 (80,166–81,222) | 727.7 | 289.6 | 551.7 |
| `mayo-5` | `v2q` | public | 171,382 (170,374–172,822) | 1,142.4 | 427.6 | 507.8 |
| `mayo-5` | `v2q` | hidden | 173,990 (173,414–174,902) | 1,153.9 | 430.4 | 505.8 |

Compiling a MAYO program takes 2–18 s once per parameter set and relation. On an Apple M2 Pro the `v2` proofs take 56 ms (`mayo-2`) and 98 ms (`mayo-1`) to produce and 20 ms and 37 ms to verify.
