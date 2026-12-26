# GordieHowe

GordieHowe is a zero-knowledge proof compiler and proof system, by Chad
Sharp and Paul Grubbs.

**This is research code, not for production use.** It has not been audited,
and its interfaces, proof formats and parameters may change without notice.

This README describes GordieHowe V2, the current version. Two parameter sets select it:

- `v2` uses SHA-256, GF(2^128) for hashing, fields of 122 to 138 bits for the lattice proofs, and
  the P-256 base field for ECDSA.
- `v2q` uses SHA-384, GF(2^256) for hashing, and fields of 253 to 272 bits for the lattice proofs.

Knowledge soundness in bits of the emulated ML-DSA-44 and Falcon-512 proofs of possession, in the
random-oracle model (ROM) and the quantum random-oracle model (QROM), at the default per-round
target and at the highest one (see [Soundness targets](#soundness-targets)):

| Parameter set | ROM, default | ROM, highest | QROM, default | QROM, highest |
|---|---|---|---|---|
| `v2` | 123.0 | 126.6 | 60.2 | 62.2 |
| `v2q` | 191.7 | 191.7 | 124.2 | 125.9 |

The `v2q` ROM figure is set by the 48-byte digest.

Zero knowledge is statistical (everlasting). It holds against computationally unbounded
adversaries that make a bounded number of oracle queries, with an error that grows with that
number. It is machine-checked for the emulated proofs of possession, in the ROM at `v2` and in the
QROM at `v2q`.

The earlier version, V1, keeps its parameter sets `narrow` and `wide`, which produce the same proofs
as before. `narrow` corresponds to `v2` and `wide` to `v2q`. V2 proofs are less than half the size of V1
proofs at the corresponding set and take less time to produce and to check.

## Results

Every figure in this README is from one benchmark run on one host with an AMD EPYC 9754
(128 cores), under the `performance` CPU governor. Times are medians of 27 proofs, in milliseconds. Prover time covers witness
generation, commitment and proving. Proof sizes are in bytes at a fixed seed, and vary by at most
2.9 KB across seeds.

| Statement, parameter set | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|
| ECDSA mDL, `v2` | 98,067 | 63.9 | 25.2 | 17.0 | 7.7 |
| ML-DSA-44 emulated, `v2` | 87,107 | 41.2 | 16.0 | 11.2 | 5.0 |
| Falcon-512 emulated, `v2` | 81,523 | 30.2 | 10.9 | 7.9 | 3.6 |
| ML-DSA-44 native, `v2` | 66,815 | 42.1 | 16.9 | 12.3 | 6.2 |
| Falcon-512 native, `v2` | 73,743 | 55.8 | 22.0 | 18.2 | 8.5 |
| SLH-DSA-SHA2-128s, `v2` | 245,876 | 1482.0 | 524.3 | 243.3 | 94.3 |
| SLH-DSA-SHAKE-128s, `v2` | 307,012 | 2736.6 | 973.8 | 489.9 | 178.4 |
| ML-DSA-44 emulated, `v2q` | 195,441 | 98.5 | 37.7 | 28.0 | 12.3 |
| Falcon-512 emulated, `v2q` | 179,937 | 64.5 | 21.7 | 17.3 | 7.2 |
| ML-DSA-44 native, `v2q` | 148,318 | 116.9 | 45.6 | 37.9 | 17.9 |
| Falcon-512 native, `v2q` | 160,159 | 362.6 | 142.1 | 133.6 | 63.0 |
| SLH-DSA-SHA2-128s, `v2q` | 503,065 | 2625.1 | 898.3 | 559.9 | 226.6 |
| SLH-DSA-SHAKE-128s, `v2q` | 634,249 | 4502.9 | 1583.7 | 1049.8 | 407.6 |

- The *mDL presentation* proves that the prover holds an ISO 18013-5 mobile driving licence
  signed by a given issuer, revealing one attribute.
- A *proof of possession* proves that the prover holds a valid signature on a hidden message
  under a public key.
- *Emulated* and *native* are two encodings of a lattice signature's arithmetic. The emulated
  form emulates the scheme's integers in an extension of the Goldilocks field. The native form
  works in an extension of the scheme's own prime field. SLH-DSA verification is hashing, and its
  proof uses one binary field.

### Memory

Peak resident memory in megabytes (10^6 bytes). The prover and the verifier each run in their own
process, which loads the compiled statement from a file and proves or verifies once. The figure is
the median over three processes of the largest resident set, so it includes the program and the
loaded statement. Compiling the statement is a separate step, done once in advance.

| Statement, parameter set | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|
| ECDSA mDL, `v2` | 38 | 42 | 25 | 25 |
| ML-DSA-44 emulated, `v2` | 38 | 42 | 28 | 27 |
| Falcon-512 emulated, `v2` | 36 | 38 | 27 | 25 |
| ML-DSA-44 native, `v2` | 38 | 40 | 25 | 27 |
| Falcon-512 native, `v2` | 44 | 44 | 28 | 32 |
| SLH-DSA-SHA2-128s, `v2` | 768 | 833 | 264 | 264 |
| SLH-DSA-SHAKE-128s, `v2` | 1319 | 1358 | 503 | 503 |
| ML-DSA-44 emulated, `v2q` | 53 | 59 | 31 | 36 |
| Falcon-512 emulated, `v2q` | 48 | 52 | 29 | 32 |
| ML-DSA-44 native, `v2q` | 50 | 55 | 31 | 33 |
| Falcon-512 native, `v2q` | 85 | 87 | 41 | 48 |
| SLH-DSA-SHA2-128s, `v2q` | 1512 | 1670 | 919 | 919 |
| SLH-DSA-SHAKE-128s, `v2q` | 2465 | 2541 | 1542 | 1543 |

### Comparison with Longfellow V2

Both systems prove the mDL presentation of the same document, with one attribute, on the same
host. Longfellow V2 is at commit `f3e77e22` of longfellow-zk, and its prover and verifier run on one
thread.

| | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads | Per-round soundness |
|---|---|---|---|---|---|---|
| Longfellow V2 | 136,623 | 181.2 | | 103.0 | | 2/(2^128 - 1) |
| GordieHowe V2 | 98,067 | 63.7 | 25.3 | 16.9 | 7.7 | 2^-123 |
| GordieHowe V2, Longfellow's target | 98,148 | 73.7 | 26.7 | 16.9 | 7.7 | 2/(2^128 - 1) |

- **Timed region.** The prover's witness generation, commitment and proving, and the verifier's
  setup and verification. Document parsing and proof serialization would add at most 0.3 ms.
- **Protocol.** Three processes per configuration, each with warm-up proofs and nine measured
  ones, the two systems interleaved.
- **Where the time goes,** on one thread. Commitment takes 28.2 ms in Longfellow V2 and 24.9 ms in
  GordieHowe V2. The rest of proving takes 153.0 ms and 38.8 ms.
- **The circuits differ.** Both hash the complete signed object in a 40-block SHA-256 circuit, verify the
  issuer's and the device's ECDSA signatures, compare the validity dates with a public time,
  check the document type and recompute the disclosed attribute's digest. Each circuit also
  makes checks of its own.

## Design

GordieHowe began as a fork of [Longfellow](https://github.com/google/longfellow-zk), the proof
system of Frigo and shelat for mDL presentations. V2 adopts the main ideas of Longfellow V2: the
polynomial batching of the opening test, a sumcheck that carries one claim per layer, a final seal
over the proof, which GordieHowe extends to the branches of its forked transcript, and a link in
the exponent between two fields.

GordieHowe V2 differs from Longfellow V2 in the following ways.

The proof system:

- **A zerocheck for low-degree constraints.** Low-degree constraints, such as the rounds of a
  hash function, are dispatched by batched zerochecks over committed values, with a univariate
  skip in the first round. Longfellow V2 evaluates them as layers of its sumcheck circuit.
- **Lookups,** checked by a log-derivative argument.
- **An improved Polygero.** The proximity test runs immediately after the commitment, which fixes
  the decoding before any later challenge. A short masked sumcheck then checks the linear
  constraints. It ends in one combination of the rows, and fresh uniform weights in that combination
  also bind every witness row to the decoded candidate. The analysis then needs only enough agreeing
  columns to decode the rows with a bounded number of errors, every round has a round-by-round
  error, and the verifier opens fewer columns. At Longfellow's mDL parameters our analysis needs 46
  columns in place of 84.
- **Grinding.** The prover searches for a nonce before some challenges. In the column round this
  lowers the number of opened columns. In any other phase whose challenges exceed the target, such
  as a lookup's, it takes the place of a second draw.
- **A per-round soundness target** that each application states (see below).
- **A forked transcript.** Independent parts of a proof are produced and checked on separate
  threads.

Fields:

- **Proofs over extensions of small prime fields,** those of the Goldilocks prime and of the
  Falcon and ML-DSA moduli, which the lattice proofs use. Longfellow V2's applications prove over
  GF(2^128) and the P-256 base field.
- **A choice of field link.** GordieHowe links two fields either by a message authentication code,
  as Longfellow V1 does, or by Longfellow V2's link in the exponent, and each statement picks one.

Security analysis:

- **An analysis in the quantum random-oracle model,** machine-checked in Lean (see
  [Formalization](#formalization)). Longfellow V2's machine-checked analysis is in the classical
  random-oracle model.
- **A certifying compiler.** The compiler exports a program and its sumcheck circuits to Lean with
  certificates, and Lean checks that each circuit enforces the checks assigned to it, accepts the
  honest input and has its listed shape. The headline theorems use these facts as proved results.
  At V2 the ML-DSA-44 and Falcon-512 proofs of possession and ring signatures are exported.
  Longfellow V2's Lean results take its compiled circuits as given.

### Soundness targets

Each application states a *per-round soundness target*: the largest probability that one
round's challenge lets a false statement through. The compiler strengthens rounds until they meet
it, and stops with an error that names the phase if it cannot. The proofs of possession and the
ML-DSA-44 and Falcon-512 ring signatures use 2^-123 at `v2` and 2^-251 at `v2q`, and the `v2` mDL uses
2^-123. Falcon-512's native field at `v2`, F_12289^9, has about 2^122.3 elements, and its rounds
use 2^-118.5. The highest target is 2/(M - 1), with M the order of the
smallest field in the proof: 2/(2^128 - 1) for the mDL, about 2^-127 for the other `v2`
statements over fields of 128 bits or more, about 2^-121.3 for Falcon-512 native at `v2`, about
2^-255 at `v2q`, and about 2^-252 for the native ML-DSA-44 proofs at `v2q`. Reaching it costs prover time: the `v2` mDL proof
takes 73.7 ms in place of 63.7 ms on one thread (see the Longfellow comparison).

## Formalization

These V2 statements have machine-checked theorems in Lean:

- **The ML-DSA-44 and Falcon-512 proofs of possession, emulated,** at `v2` and `v2q`: knowledge
  soundness, completeness, everlasting zero knowledge, unconditional witness indistinguishability
  and weak online simulation extractability, in the random-oracle model at `v2` and the quantum
  random-oracle model (QROM) at `v2q`. Knowledge soundness is certified at 123.05 bits (ML-DSA-44) and 123.09 bits (Falcon-512) at `v2`
  and 191.70 bits at `v2q` in the random-oracle model, and 124.24 bits at `v2q` in the QROM. At
  `v2q` the theorems also include Unruh-style simulation extractability in the QROM.
- **The ML-DSA-44 and Falcon-512 ring signatures, native and carrier,** at `v2` and `v2q`:
  insider and joint unforgeability, anonymity and completeness.

Lean also checks the programs and GKR certificates of the native ML-DSA-44 and Falcon-512 proofs
of possession at `v2` and `v2q`, and of the `v2` mDL. The V1 parameter sets keep their own
machine-checked theorems.

## Build and test

Requires an x86-64 Linux host, git, and Nix with flakes. The build enters a pinned shell (clang 21,
CMake and the libraries) and needs no other tools.

```sh
scripts/build.sh                                         # build everything and run every test
nix develop -c ctest --test-dir build -R MLDSAEmulated   # one test
```

`--jobs N` sets the build's parallelism (default: every CPU) and `--test-jobs N` CTest's (default at
most 8). The post-quantum mDL tests at the QROM parameters need about 1.2 GB each. On a 64-core
host the build and tests take about 20 minutes. Without GFNI and AVX-512, three GFNI kernel tests report as skipped.

**aarch64.** `scripts/cross_aarch64.sh` cross-builds the benches and the aarch64 tests on an
x86-64 host, for a Cortex-A76 with the crypto extension by default (`AARCH64_CXXFLAGS` sets
others, which must keep the crypto extension). GF(2^k) arithmetic uses PMULL and the bit-sliced kernels use NEON. The executables load
their libraries from `/nix/store`, and `scripts/cross_aarch64.sh --closure build-aarch64` lists
the store paths to copy to the target.

## Running an example

```sh
nix develop -c build/bench/mldsa_emulated_bench bench --profile v2 --reps 3
```

Each application has such an executable in `build/bench/`. `--profile v2` and `--profile v2q`
select V2, and `narrow` and `wide` select V1 (`lib/params/param_sets.h`).
`lib/gordiehowe/examples/README.md` says which file to read in each application.

`repro.sh` reruns the measurements behind the V1 paper's tables, and `repro.sh --smoke` checks
each stage for correctness only.

## Layout

- `lib/gordiehowe/`: the language, compiler, proof system and tests. `examples/` holds the
  applications.
- `lib/`: the Longfellow files we modified or derived from, at their Longfellow paths, and our
  host and library code beside them. `docs/longfellow-changes.md` lists each one and its change.
- `third_party/longfellow/`: the Longfellow files we use unchanged, from Longfellow at d5e6be77.
- `comparisons/longfellow/`: the Longfellow baselines, on upstream at d5e6be77.
- `benchmarks/`, `analysis/`: the benchmark driver, comparisons and table scripts.
- `formal/`: the Lean library (`formal/README.md`).

## License

Apache License 2.0 (`LICENSE`). Includes code from Longfellow ZK (Google LLC, Apache-2.0) and XKCP
(CC0 1.0, one file under the CRYPTOGAMS license). See `NOTICE`.
