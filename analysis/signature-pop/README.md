# Proofs of possession of the NIST additional-signature candidates

This directory holds the tooling and measurements for [the plan](../../docs/signature-pop.md): the pinned reference packages, the fixtures made from them, and the benchmark records.

## Fixtures

```sh
analysis/signature-pop/fetch.sh /path/to/refs            # download, check SHA-256, extract
analysis/signature-pop/make_fixtures.sh /path/to/refs /path/to/fixtures uov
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
