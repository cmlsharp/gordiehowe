# GordieHowe

GordieHowe is a zero-knowledge proof compiler and proof system, by Chad
Sharp and Paul Grubbs.

**This is research code, not for production use.** It has not been audited,
and its interfaces, proof formats and parameters may change without notice.

## GordieHowe V2

This repository includes a second version of the proof system. V2 proofs are less than half the
size of V1 proofs and take less time to produce and to check. Its security theorems are machine-checked for the emulated ML-DSA-44 and
Falcon-512 proofs of possession and for the ML-DSA-44 and Falcon-512 ring signatures, at both V2
parameter sets. The native proofs of possession and the mDL presentation do not have V2 theorems
yet (see [Formalization](#formalization)).

V2 is selected by two new parameter sets:

- `v2` uses 128-bit fields and SHA-256.
- `v2q` uses 256-bit fields and SHA-384. It gives up to 125.9 bits of security in the quantum
  random-oracle model (QROM): the bound of the machine-checked QROM knowledge-soundness theorem
  for the emulated ML-DSA-44 and Falcon-512 proofs of possession, evaluated at the highest
  per-round target, 2/(2^256 - 1).

The V1 parameter sets, `narrow` and `wide`, are unchanged by V2 and produce the same proofs as
before.

The figures in this section are from one benchmark run on one x86-64 host, except the table under
[Higher targets](#higher-targets), which is from a second run on the same host.

### Results at a glance

Times are in milliseconds.

| Statement | Version | Proof | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|---|
| ECDSA mDL presentation | V1 | 282 KB | 103.9 | 46.3 | 54.0 | 24.8 |
| | V2 | 98 KB | 71.1 | 27.5 | 18.5 | 8.2 |
| ML-DSA-44 proof of possession | V1 | 218 KB | 56.5 | 24.5 | 27.1 | 12.0 |
| | V2 | 87 KB | 43.0 | 16.2 | 12.0 | 5.3 |
| Falcon-512 proof of possession | V1 | 203 KB | 40.4 | 15.8 | 19.2 | 7.7 |
| | V2 | 82 KB | 32.3 | 11.8 | 9.0 | 4.2 |

On the mDL presentation, Longfellow V2 produces a 137 KB proof in 181 ms and verifies it in
103 ms on the same host, on one thread. The sections below give the exact figures, the measurement
protocol and the differences between the two systems.

### Relation to Longfellow V2

GordieHowe began as a fork of [Longfellow](https://github.com/google/longfellow-zk), the
proof system of Frigo and shelat for mobile driving licence (mDL) presentations. Longfellow has
since merged a second version into the main branch of its repository. It is not yet in a tagged
release. GordieHowe V2 adopts that version's main ideas and combines them with the parts of
GordieHowe that Longfellow does not have.

From Longfellow V2:

- **Polynomial batching of the opening test.** The prover commits to its witness as rows of a
  Reed–Solomon code and opens a few columns. One random polynomial combination of the rows now
  serves the checks that previously needed separate responses.
- **A sumcheck with one evaluation claim per layer,** and a final check that is linear in the
  committed values. The earlier form carried two claims per layer and needed committed products.
- **A seal.** A final digest over the closing digests of the transcript's branches, appended to
  the proof. It removes the sum of all round errors from the classical knowledge bound, so that
  bound no longer grows with the number of rounds.
- **A link in the exponent** between values held in two different fields (see
  [Linking the two fields](#linking-the-two-fields)).

Kept from GordieHowe:

- **Hashing outside the sumcheck.** The intermediate values of SHA-256 are committed and checked
  by a batched zero check. Longfellow evaluates the hash inside its sumcheck.
- **Parallel proving and verification.** The transcript forks and joins, so independent parts of
  a proof are produced and checked on separate threads.
- **Lookups,** and a message authentication code that links values held in two different fields.
- **Statements over fields of odd characteristic,** which the ML-DSA and Falcon proofs use.
- **A parameter set for quantum adversaries.**
- **A compiler.** Statements are written as programs and compiled to circuits.

New in GordieHowe V2:

- **An evaluation test.** The opening test's linear constraints are reduced, by a short masked
  sumcheck, to a single row combination. The verifier then opens fewer columns.
- **An early batching response.** The prover answers the batching challenge immediately after
  committing, which fixes the committed witness before any later challenge is drawn.
- **A second batching inside the evaluation test.** The evaluation test's response is also a
  second random combination of the witness rows. This removes a list-size term from the
  soundness analysis without adding a row or a response to the proof.
- **A per-application soundness target** (see below).

### Soundness targets

The verifier's challenges arrive in rounds. For each round there is a probability that an unlucky
challenge lets a false statement through. The *per-round soundness target* is the largest such
probability the compiler will allow in any round. Each application states its target. The compiler
strengthens individual rounds until they meet it, and stops with an error that names the round if
it cannot.

The proofs of possession and the mDL use 2^-123 at `v2` and
2^-251 at `v2q`. A field with fewer than 2^123 elements cannot meet 2^-123. Falcon-512 in its native
encoding has one such field, and the rounds over that field have the target 2^-108. The ring
signatures have these targets:

| Ring signature | `v2` target | `v2q` target |
| --- | --- | --- |
| ML-DSA-44 native | 2^-123 | 2^-239 |
| ML-DSA-44 carrier | 2^-113.5 | 2^-241 |
| Falcon-512 native | 2^-108 | 2^-251 |
| Falcon-512 carrier | 2^-114.5 | 2^-242.5 |

Higher targets are available at a cost in prover time (see [Higher targets](#higher-targets)).

### Results

Reading the tables:

- *mDL presentation*: a proof that the prover holds an ISO 18013-5 mobile driving licence signed
  by a given issuer, revealing one attribute.
- *Proof of possession*: a proof that the prover holds a valid ML-DSA-44 or Falcon-512 signature
  on a hidden message under a public key.
- *Emulated* and *native* are two encodings of the lattice signature's arithmetic. The emulated
  form works in an extension of the Goldilocks field and emulates the scheme's integers there.
  The native form works in an extension of the scheme's own prime field.
- Times are medians of 27 proofs, in milliseconds, measured under the `performance` CPU governor.
  Prover time covers witness generation, commitment and proving.
- Proof sizes are in bytes, at a fixed random seed. Across the 27 seeds of a row, the size varies
  by at most 4.0 KB.

V2:

| Statement, parameter set | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|
| ECDSA mDL, `v2` | 98,067 | 71.1 | 27.5 | 18.5 | 8.2 |
| ML-DSA-44 emulated, `v2` | 87,107 | 43.0 | 16.2 | 12.0 | 5.3 |
| Falcon-512 emulated, `v2` | 81,523 | 32.3 | 11.8 | 9.0 | 4.2 |
| ML-DSA-44 native, `v2` | 66,815 | 43.6 | 16.9 | 13.0 | 6.4 |
| Falcon-512 native, `v2` | 72,366 | 53.5 | 21.3 | 20.1 | 8.8 |
| ML-DSA-44 emulated, `v2q` | 195,441 | 105.7 | 38.4 | 30.1 | 13.4 |
| Falcon-512 emulated, `v2q` | 179,937 | 70.0 | 23.4 | 19.5 | 7.9 |
| ML-DSA-44 native, `v2q` | 148,318 | 120.2 | 46.2 | 38.8 | 18.9 |
| Falcon-512 native, `v2q` | 160,159 | 365.4 | 134.5 | 135.0 | 61.1 |

V1, built from the same commit:

| Statement, parameter set | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|
| ECDSA mDL, `narrow` | 282,170 | 103.9 | 46.3 | 54.0 | 24.8 |
| ML-DSA-44 emulated, `narrow` | 218,310 | 56.5 | 24.5 | 27.1 | 12.0 |
| Falcon-512 emulated, `narrow` | 203,342 | 40.4 | 15.8 | 19.2 | 7.7 |
| ML-DSA-44 native, `narrow` | 165,757 | 62.8 | 28.2 | 33.1 | 15.3 |
| Falcon-512 native, `narrow` | 184,600 | 76.1 | 35.3 | 39.9 | 18.8 |
| ML-DSA-44 emulated, `wide` | 564,128 | 140.3 | 58.7 | 62.7 | 29.2 |
| Falcon-512 emulated, `wide` | 525,448 | 89.4 | 32.9 | 40.3 | 15.8 |
| ML-DSA-44 native, `wide` | 438,729 | 230.5 | 104.3 | 109.7 | 57.7 |
| Falcon-512 native, `wide` | 432,677 | 614.7 | 272.3 | 302.3 | 163.1 |

`narrow` corresponds to `v2` and `wide` to `v2q`. The V1 per-round target is 2^-113.5 at `narrow`.

### Comparison with Longfellow V2

Both systems prove the mDL presentation of the same document, with one attribute, on the same
host. Longfellow V2 is at commit `f3e77e22` of longfellow-zk. It has no multi-threaded prover or
verifier, so it has no four-thread figures.

| | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads | Per-round soundness |
|---|---|---|---|---|---|---|
| Longfellow V2 | 136,623 | 181.4 | | 102.5 | | 2/(2^128 - 1) |
| GordieHowe V2 | 98,067 | 71.0 | 27.6 | 18.7 | 8.1 | 2^-123 |
| GordieHowe V2, highest target | 98,148 | 81.4 | 29.5 | 18.5 | 8.1 | 2/(2^128 - 1) |

How the measurement was made:

- **Timed region.** For the prover: witness generation, commitment and proving. For the verifier:
  setup and verification. Loading the circuit, parsing the document and serializing the proof are
  outside the timed region on both sides. Including document parsing and serialization adds at most
  0.2 ms to each figure.
- **Protocol.** Three processes per configuration, each with warm-up proofs followed by nine
  measured ones, the two systems interleaved.
- **Where the time goes,** on one thread. Commitment takes 28.2 ms in Longfellow V2 and 25.0 ms in
  GordieHowe V2. The rest of proving takes 153.2 ms and 46.0 ms.

What differs between the two sides:

- **The circuits.** Each system uses its own circuit for the presentation. Both hash the complete
  signed object in a buffer of 40 SHA-256 blocks, verify the issuer's and the device's ECDSA
  signatures, compare the validity dates with a public time, check the document type, and
  recompute the disclosed attribute's digest. The two lists of checks are not identical.
- **The soundness targets,** as the last column shows. The third row is GordieHowe V2 at
  Longfellow V2's per-round soundness.
- **The random generators.** Each system uses its own.

### Higher targets

Raising the per-round target above the default costs prover time, because the compiler uses
narrower steps in the zero check. The highest target is 2 divided by the number of possible
challenges in the smallest field. For `v2` that is 2/(2^128 - 1).

| Statement, parameter set | Largest round error | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|---|
| ECDSA mDL, `v2` | 2^-126.99 | 98,148 | 80.9 | 29.3 | 18.5 | 8.1 |
| ML-DSA-44 emulated, `v2` | 2^-126.99 | 86,021 | 50.5 | 18.1 | 12.0 | 5.3 |
| Falcon-512 emulated, `v2` | 2^-126.99 | 81,461 | 38.3 | 14.7 | 9.2 | 4.3 |
| ML-DSA-44 emulated, `v2q` | 2^-254.99 | 190,019 | 129.4 | 44.3 | 30.3 | 13.5 |
| Falcon-512 emulated, `v2q` | 2^-254.99 | 176,243 | 87.7 | 28.8 | 19.5 | 8.0 |

### Linking the two fields

A statement such as the mDL uses two fields: a binary field for hashing and a prime field for
elliptic-curve arithmetic. Some values, such as a message digest, appear in both, and the proof
must show that the two copies are equal. GordieHowe has two ways to do this.

- **A message authentication code (MAC).** This is the default. It works for any pair of fields
  and for any use of the linked values.
- **A link in the exponent,** the technique of Longfellow V2. It gives a smaller proof, and it
  applies only when the linked values are used by the sumcheck circuit alone.

An application chooses between them. The mDL application uses the exponent link at `v2`:

| mDL, `v2` | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|
| Exponent link | 98,067 | 71.1 | 27.5 | 18.5 | 8.2 |
| MAC | 105,312 | 76.1 | 26.8 | 18.4 | 8.1 |

The lattice statements use their linked values in modular arithmetic outside the sumcheck circuit,
so they keep the MAC.

### Formalization

The V1 parameter sets have machine-checked security theorems in Lean, and those are unaffected by
V2.

The V2 Lean development is in progress. The following V2 statements have machine-checked
theorems:

- **The ML-DSA-44 and Falcon-512 proofs of possession, emulated,** at `v2` and `v2q`: knowledge
  soundness, completeness, everlasting zero knowledge, unconditional witness indistinguishability
  and weak online simulation extractability. At `v2` the theorems are in the random-oracle model,
  and at `v2q` in the quantum random-oracle model. The knowledge-soundness theorems are stated at the per-round
  errors the compiler exports for each statement. Further theorems certify the bit security of
  knowledge soundness in the random-oracle model: at least 123.05 bits at
  `v2` and 191.70 at `v2q`. In the quantum random-oracle model they certify at least 124.24 bits
  at `v2q`.
- **The ML-DSA-44 and Falcon-512 ring signatures, native and carrier,** at `v2` and `v2q`:
  insider and joint unforgeability, anonymity and completeness.

The other V2 statements have no assembled theorem yet: the native proofs of possession and the
ECDSA mDL presentation. For these, the soundness targets in this section are figures computed by
the compiler. The native ML-DSA-44 and Falcon-512 proofs of possession are exported at `v2` and
`v2q`, and Lean checks their programs and the GKR certificates of their circuits. The mDL at
`v2` uses a link in the exponent between two of its domains. The V2 export does not yet cover
this link, so the mDL has no V2 Lean configuration or certificate, and the seal over the link is
not yet proved.

## Build and test

Requires an x86-64 Linux host, git, and Nix with flakes; the build enters a
pinned shell (clang 21, CMake and the libraries) and needs no other tools.

```sh
scripts/build.sh            # build everything and run every test
nix develop -c ctest --test-dir build -R MLDSAEmulated   # one test
```

`--jobs N` sets the build's parallelism (default: every CPU) and
`--test-jobs N` CTest's (default at most 8). The post-quantum mDL tests
at the QROM parameters need about 1.2 GB each. On a 64-core host the
build and tests take about 20 minutes. Without GFNI and AVX-512, three
GFNI kernel tests report as skipped.

### aarch64

On aarch64, GF(2^128) and GF(2^256) arithmetic uses PMULL and the
bit-sliced kernels use NEON (`lib/sumcheck/skip_neon.h`); defining
`PROOFS_NO_NEON` selects the portable code. The aarch64 build is a cross
build on an x86-64 Linux host, in the flake's `aarch64-cross` shell:

```sh
scripts/cross_aarch64.sh                # lib/: the benches, report_bench and the aarch64 tests
scripts/cross_aarch64.sh --baselines    # the ML-DSA and Falcon split baselines
scripts/cross_aarch64.sh --closure build-aarch64   # the /nix/store paths they load
```

The flags default to a Cortex-A76 (Raspberry Pi 5) with the crypto
extension; `AARCH64_CXXFLAGS` sets others, which must keep the crypto
extension. The executables load the shell's aarch64 libraries from
`/nix/store`, so the target needs Nix and those store paths:
`nix-store --export $(nix-store -qR PATH...) | ssh HOST nix-store --import`
copies the paths `--closure` lists with their dependencies, and
`nix-store --add-root LINK --realise PATH` on the target keeps each from
garbage collection. The executables then run there from a copy of the
build directory.
The shell's OpenSSL is built with its ARMv8 assembly (SHA-2, AES, PMULL);
`openssl_asm_test` checks it on the target.

## Running an example

```sh
nix develop -c build/bench/mldsa_emulated_bench bench --profile narrow --reps 3
```

Each application has such an executable in `build/bench/`; `--profile
narrow` selects the ROM parameters, `--profile wide` the QROM
parameters, and `--profile v2` and `--profile v2q` the V2 parameters (the
profiles of the V2 proof system's components, at the ROM and at the QROM
parameters' values; `lib/params/param_sets.h`).
`lib/gordiehowe/examples/README.md` says which file to read in
each application.

## Reproducing the papers' tables

`repro.sh` reruns every measurement behind the papers' tables, and
`repro.sh --smoke` checks each stage for correctness only. The paper's figures
were measured on a 128-core AMD EPYC 9754 with no other large jobs running;
`repro.sh` warns when the host could disturb the timings.

## Layout

- `lib/gordiehowe/`: the language, compiler, proof system and tests;
  `examples/` holds the applications.
- `lib/`: also the Longfellow files we modified or derived from, at their
  Longfellow paths, and our host and library code beside them;
  `docs/longfellow-changes.md` lists each one and its change.
- `third_party/longfellow/`: the Longfellow files we use unchanged, from
  Longfellow at d5e6be77.
- `comparisons/longfellow/`: the Longfellow baselines, on upstream at
  d5e6be77.
- `benchmarks/`, `analysis/`: the benchmark driver, comparisons and table
  scripts.
- `formal/`: the Lean library (`formal/README.md`).

## License

Apache License 2.0 (`LICENSE`). Includes code from Longfellow ZK (Google
LLC, Apache-2.0) and XKCP (CC0 1.0, one file under the CRYPTOGAMS license);
see `NOTICE`.
