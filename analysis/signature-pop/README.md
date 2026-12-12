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

The FAEST, MQOM, SDitH and SQIsign systems need 13 to 113 GB and minutes to compile, and their times depend on the state of the process: a proof touches tens of GB, and a system measured after a larger one in the same process, whose heap is already mapped, proves up to a quarter faster and verifies up to twice as fast as in a process of its own. The tables below are from one process per scheme, except the run of all schemes at the end. `sigpop_bench list` shows each set's need, and `bench` skips a set that needs more than half of the machine's memory, with a note, unless `--any-memory` is given. Their fixtures other than MQOM's and SQIsign's are not checked in. `make_fixtures.sh` builds them.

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

## FAEST

FAEST v3, both 128f sets (`lib/gordiehowe/examples/faest/`). `yaesu`, a second AMD EPYC 9754, one pinned thread, 12 December 2026, medians of 5 proofs at `v2` (with the negative cases) and of 3 at `v2q`. The two sets ran at the same time on different cores, next to other jobs, so read times as good to about 20%. Peak memory is per process, which ran both relations.

| Set | Parameters | Message | Proof (B), median (range) | Prove (s) | Verify (s) | Compile (s) | Peak memory |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| `faest-em-128f` | `v2` | public | 371,912 (371,304–372,040) | 15.3 | 5.27 | 254 | 53.8 GB |
| `faest-em-128f` | `v2` | hidden | 371,752 (371,368–372,040) | 14.7 | 5.17 | 201 | |
| `faest-em-128f` | `v2q` | public | 747,802 (747,802–748,234) | 31.1 | 13.8 | 303 | 69.8 GB |
| `faest-em-128f` | `v2q` | hidden | 748,282 (747,994–748,474) | 27.1 | 9.13 | 252 | |
| `faest-128f` | `v2` | public | 467,784 (467,624–467,944) | 22.9 | 6.17 | 411 | 87.8 GB |
| `faest-128f` | `v2` | hidden | 467,752 (467,528–467,976) | 22.5 | 7.49 | 338 | |
| `faest-128f` | `v2q` | public | 951,312 (950,880–952,464) | 47.8 | 15.7 | 549 | 113.1 GB |
| `faest-128f` | `v2q` | hidden | 952,032 (951,072–952,320) | 43.5 | 15.2 | 395 | |

The public and hidden verify times differ by more than the relations do (13.8 s against 9.1 s for `faest-em-128f` at `v2q`): that is the other load, not the message mode. FAEST-EM-128f has 3.87 million S-boxes and 86 million circuit terms. Its `v2` proving time splits into 6.5 s for the GKR circuit, 2.5 s for packing, 2.4 s for the two AES batches, 1.3 s for commitment and 0.5 s for Keccak. With eight threads the `v2` public proofs take 6.1 s (FAEST-EM-128f) and 8.7 s (FAEST-128f).

## MQOM

`MQOM3-L1-gf16-fast-ct` (`lib/gordiehowe/examples/mqom/`). `icom`, one pinned thread, 12 December 2026, medians of 9 proofs with the negative cases, on an idle machine (load average 2 to 4).

| Set | Parameters | Message | Proof (B), median (range) | Prove (s) | Verify (s) | Build + compile (s) | Peak memory |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| `mqom-L1-gf16-fast-ct` | `v2` | public | 354,680 (354,424–354,968) | 8.75 | 3.80 | 86 + 169 | 15.3 GB |
| `mqom-L1-gf16-fast-ct` | `v2` | hidden | 354,648 (354,296–354,904) | 8.51 | 3.46 | 86 + 157 | |
| `mqom-L1-gf16-fast-ct` | `v2q` | public | 720,474 (719,610–720,906) | 13.5 | 7.18 | 87 + 185 | 20.2 GB |
| `mqom-L1-gf16-fast-ct` | `v2q` | hidden | 720,378 (719,610–721,338) | 13.5 | 6.30 | 87 + 174 | |

The system has 4.18 million S-boxes and 912 SHAKE128 permutations. Its AES runs bit-sliced in the Keccak batch (`sigpop/aes_lanes.h`). The first version ran AES on `GF(2^16)` cells (`mqom/aes_cells.h`) and measured, on the same machine and protocol:

| Parameters | Message | Proof (B) | Prove (s) | Verify (s) | Build + compile (s) | Peak memory |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `v2` | public | 546,952 | 16.1 | 5.42 | 12 + 139 | 30.7 GB |
| `v2` | hidden | 547,112 | 15.5 | 4.67 | 12 + 92 | |
| `v2q` | public | 1,118,400 | 27.1 | 9.36 | 13 + 159 | 45.0 GB |
| `v2q` | hidden | 1,118,544 | 26.8 | 10.3 | 13 + 127 | |

The cell form's `v2q` run shared the machine with other users' jobs. The first relation measured in a process is slower to verify than the second. The `-partialR` entries of `sigpop_bench` prove only the first `R` of 17 repetitions without the final hash. They measure the compiler's scaling and are not proofs of possession.

## SDitH

SD-in-the-Head 3, the two level-1 fast sets (`lib/gordiehowe/examples/sdith/`). `yaesu`, one pinned thread, 12 December 2026, medians of 9 proofs with the negative cases, next to the FAEST runs above.

| Set | Parameters | Message | Proof (B), median (range) | Prove (s) | Verify (s) | Build + compile (s) | Peak memory |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| `sdith-cat1-fast-cipherpow` | `v2` | public | 359,864 (359,480–359,992) | 6.85 | 2.93 | 91 + 109 | 13.3 GB |
| `sdith-cat1-fast-cipherpow` | `v2` | hidden | 360,056 (359,640–360,280) | 7.03 | 3.09 | 92 + 110 | |
| `sdith-cat1-fast-cipherpow` | `v2q` | public | 722,698 (721,738–723,322) | 11.1 | 6.37 | 92 + 120 | 18.2 GB |
| `sdith-cat1-fast-cipherpow` | `v2q` | hidden | 723,034 (721,738–723,466) | 11.3 | 6.58 | 91 + 111 | |
| `sdith-cat1-fast` | `v2` | public | 370,200 (369,240–370,488) | 6.95 | 3.04 | 97 + 103 | |
| `sdith-cat1-fast` | `v2` | hidden | 370,072 (369,848–370,520) | 7.15 | 3.14 | 97 + 102 | |
| `sdith-cat1-fast` | `v2q` | public | 744,346 (743,578–745,354) | 12.1 | 7.06 | 97 + 113 | |
| `sdith-cat1-fast` | `v2q` | hidden | 744,682 (744,154–745,018) | 11.8 | 6.89 | 98 + 113 | |

Peak memory is for the process that ran both sets. `sdith-cat1-fast` has 4.98 million S-boxes, about the count of FAEST and MQOM, and proves in half their time: its AES is bit-sliced in the bit batch (203 million batch instances) and its GKR circuit has only 0.5 million terms. Of the 7 s, the bit batch takes about 3.6 s, commitment 1.4 s and the circuit 1.3 s.

## SQIsign

The round-3 level-1 set (`lib/gordiehowe/examples/sqisign/`). `icom`, one pinned thread, 12 December 2026, medians of 9 proofs with the negative cases. Other users' jobs ran throughout (load average 44 at the start, 183 during the `v2` hidden run, 5 at the end), so these times overstate an idle machine's. The run of all schemes below was taken idle.

| Set | Parameters | Message | Proof (B), median (range) | Prove (s) | Verify (s) | Compile (s) | Peak memory |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| `sqisign-1` | `v2` | public | 4,217,416 (4,217,160–4,217,800) | 7.79 | 1.49 | 90 | 15.9 GB |
| `sqisign-1` | `v2` | hidden | 4,218,598 (4,217,798–4,219,078) | 9.95 | 2.08 | 73 | |
| `sqisign-1` | `v2q` | public | 4,730,244 (4,729,140–4,731,588) | 19.4 | 4.75 | 107 | 19.6 GB |
| `sqisign-1` | `v2q` | hidden | 4,732,960 (4,732,096–4,734,256) | 18.3 | 4.85 | 82 | |

The proof is 4.2 MB because the group identities' quotients and carries are late committed values that travel masked in the proof. `sqisign_bench mul` measures the emulated multiplication alone: 43 microseconds to prove and about 9 to verify per multiplication at `v2` in groups of 256, 110 and 31 at `v2q`.

## One run of everything

One invocation of `sigpop_bench` over every finished set at `v2`, on the same machine while idle (load average 2 to 4 of 256 threads), 12 December 2026, medians of 27 proofs. One thread is pinned with `taskset -c 100` and `GH_THREADS=single`; four threads with `taskset -c 100-103` and `GH_THREADS=multi`. Proof sizes are the one-thread run's medians. The QR-UOV rows here supersede the ones above that were taken under load. For HQC, "message" reads "shared key".

| Set | Public: proof (B) | Prove, 1 thr (ms) | Verify, 1 thr (ms) | Prove, 4 thr (ms) | Verify, 4 thr (ms) | Hidden: proof (B) | Prove, 1 thr (ms) | Verify, 1 thr (ms) | Prove, 4 thr (ms) | Verify, 4 thr (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `uov-Ip-pkc` | 20,702 | 4.77 | 1.40 | 2.89 | 1.33 | 20,814 | 5.05 | 1.48 | 3.01 | 1.34 |
| `uov-Is-pkc` | 20,286 | 4.46 | 1.43 | 2.77 | 1.36 | 20,318 | 4.74 | 1.51 | 2.85 | 1.38 |
| `mayo-1` | 51,732 | 183.9 | 64.3 | 100.5 | 47.4 | 51,300 | 185.9 | 64.9 | 100.9 | 47.7 |
| `mayo-2` | 43,826 | 121.0 | 38.6 | 60.4 | 25.4 | 43,826 | 122.0 | 38.9 | 61.0 | 25.6 |
| `snova-I-B` | 31,264 | 22.9 | 9.10 | 13.4 | 8.87 | 32,290 | 24.1 | 9.48 | 13.9 | 9.12 |
| `snova-I-K` | 34,834 | 37.3 | 15.8 | 22.2 | 15.6 | 36,018 | 38.2 | 15.9 | 22.6 | 15.5 |
| `snova-I-S` | 28,048 | 13.9 | 5.13 | 7.93 | 4.87 | 29,008 | 15.0 | 5.45 | 8.36 | 5.07 |
| `qruov-1-l3-aes` | 75,046 | 40.9 | 14.8 | 21.1 | 12.7 | 76,998 | 42.4 | 15.1 | 21.1 | 12.7 |
| `qruov-1-l10-aes` | 103,174 | 195.5 | 84.3 | 112.9 | 80.0 | 104,934 | 197.0 | 84.4 | 113.4 | 80.0 |
| `hqc-1` | 76,002 | 47.1 | 14.3 | 19.0 | 7.63 | 76,098 | 46.7 | 14.2 | 19.0 | 7.50 |
| `hqc-3` | 87,380 | 79.8 | 24.6 | 33.3 | 13.2 | 87,572 | 79.8 | 24.5 | 33.5 | 13.2 |
| `hqc-5` | 96,404 | 119.9 | 37.9 | 51.7 | 21.3 | 96,532 | 119.7 | 37.9 | 51.5 | 21.2 |
