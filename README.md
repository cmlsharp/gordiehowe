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
- `v2q` uses 256-bit fields and SHA-384. It is sized for up to 127 bits of security in the
  quantum random-oracle model (QROM).

The V1 parameter sets, `narrow` and `wide`, are unchanged by V2 and produce the same proofs as
before.

Every figure in this section is from one benchmark run on one x86-64 host.

### Results at a glance

Times are in milliseconds.

| Statement | Version | Proof | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|---|
| ECDSA mDL presentation | V1 | 282 KB | 109.6 | 48.0 | 56.8 | 25.9 |
| | V2 | 103 KB | 76.4 | 28.8 | 20.7 | 8.9 |
| ML-DSA-44 proof of possession | V1 | 217 KB | 59.2 | 25.6 | 28.6 | 12.6 |
| | V2 | 92 KB | 51.8 | 19.8 | 15.6 | 7.3 |
| Falcon-512 proof of possession | V1 | 203 KB | 43.4 | 16.8 | 20.9 | 8.5 |
| | V2 | 85 KB | 38.1 | 14.0 | 11.8 | 5.7 |

On the mDL presentation, Longfellow V2 produces a 137 KB proof in 181 ms and verifies it in
102 ms on the same host, on one thread. The sections below give the exact figures, the measurement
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

The default target is 2^-123 at `v2` and 2^-251 at `v2q`. A field with fewer than 2^123 elements
cannot meet 2^-123. Falcon-512 in its native encoding has one such field, and the rounds over that
field have the target 2^-108. Higher targets are available at a cost in prover time (see
[Higher targets](#higher-targets)).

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
  by at most 3.2 KB.

V2:

| Statement, parameter set | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|
| ECDSA mDL, `v2` | 102,673 | 76.4 | 28.8 | 20.7 | 8.9 |
| ML-DSA-44 emulated, `v2` | 92,024 | 51.8 | 19.8 | 15.6 | 7.3 |
| Falcon-512 emulated, `v2` | 84,872 | 38.1 | 14.0 | 11.8 | 5.7 |
| ML-DSA-44 native, `v2` | 69,499 | 65.4 | 25.5 | 20.1 | 9.6 |
| Falcon-512 native, `v2` | 74,792 | 97.2 | 38.8 | 34.8 | 17.6 |
| ML-DSA-44 emulated, `v2q` | 201,350 | 124.5 | 47.3 | 38.9 | 18.3 |
| Falcon-512 emulated, `v2q` | 184,260 | 79.1 | 28.6 | 23.8 | 11.0 |
| ML-DSA-44 native, `v2q` | 152,731 | 184.7 | 72.4 | 62.0 | 28.4 |
| Falcon-512 native, `v2q` | 164,010 | 463.2 | 184.7 | 165.2 | 84.0 |

V1, built from the same commit:

| Statement, parameter set | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads |
|---|---|---|---|---|---|
| ECDSA mDL, `narrow` | 282,170 | 109.6 | 48.0 | 56.8 | 25.9 |
| ML-DSA-44 emulated, `narrow` | 217,414 | 59.2 | 25.6 | 28.6 | 12.6 |
| Falcon-512 emulated, `narrow` | 203,310 | 43.4 | 16.8 | 20.9 | 8.5 |
| ML-DSA-44 native, `narrow` | 164,573 | 93.0 | 41.9 | 42.0 | 21.0 |
| Falcon-512 native, `narrow` | 185,656 | 128.9 | 60.1 | 63.2 | 34.5 |
| ML-DSA-44 emulated, `wide` | 564,080 | 141.7 | 59.8 | 63.5 | 30.4 |
| Falcon-512 emulated, `wide` | 524,728 | 90.6 | 34.1 | 41.0 | 17.0 |
| ML-DSA-44 native, `wide` | 439,065 | 234.3 | 109.3 | 110.8 | 59.8 |
| Falcon-512 native, `wide` | 432,197 | 626.7 | 287.2 | 308.2 | 176.2 |

`narrow` corresponds to `v2` and `wide` to `v2q`. The V1 per-round target is 2^-113.5 at `narrow`.

### Comparison with Longfellow V2

Both systems prove the mDL presentation of the same document, with one attribute, on the same
host. Longfellow V2 is at commit `f3e77e22` of longfellow-zk. It has no multi-threaded prover or
verifier, so it has no four-thread figures.

| | Proof (B) | Prove, 1 thread | Prove, 4 threads | Verify, 1 thread | Verify, 4 threads | Per-round soundness |
|---|---|---|---|---|---|---|
| Longfellow V2 | 136,623 | 181.3 | | 102.4 | | 2/(2^128 - 1) |
| GordieHowe V2 | 102,673 | 76.2 | 29.1 | 20.6 | 8.8 | 2^-123 |
| GordieHowe V2, highest target | 103,265 | 94.8 | 32.0 | 20.6 | 8.9 | 2/(2^128 - 1) |

How the measurement was made:

- **Timed region.** For the prover: witness generation, commitment and proving. For the verifier:
  setup and verification. Loading the circuit, parsing the document and serializing the proof are
  outside the timed region on both sides. Including document parsing and serialization adds about
  0.2 ms to each figure.
- **Protocol.** Three processes per configuration, each with warm-up proofs followed by nine
  measured ones, the two systems interleaved.
- **Where the time goes,** on one thread. Commitment takes 28.3 ms in Longfellow V2 and 24.5 ms in
  GordieHowe V2. The rest of proving takes 152.9 ms and 51.7 ms.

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
| ECDSA mDL, `v2` | 2^-126.99 | 103,265 | 95.5 | 31.8 | 20.7 | 8.9 |
| ML-DSA-44 emulated, `v2` | 2^-126.99 | 91,130 | 59.6 | 21.5 | 15.6 | 7.3 |
| Falcon-512 emulated, `v2` | 2^-126.99 | 84,586 | 46.7 | 16.9 | 11.8 | 5.7 |
| ML-DSA-44 emulated, `v2q` | 2^-254.99 | 196,912 | 141.3 | 50.3 | 39.1 | 18.5 |
| Falcon-512 emulated, `v2q` | 2^-254.99 | 181,614 | 95.3 | 31.2 | 24.1 | 11.1 |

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
| Exponent link | 102,673 | 76.4 | 28.8 | 20.7 | 8.9 |
| MAC | 108,446 | 81.3 | 28.0 | 20.8 | 8.8 |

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
  errors the compiler exports for each statement.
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

### GPU backend (experimental)

`-DGORDIEHOWE_MLX=ON` builds a device backend that runs column hashing,
Merkle levels and Goldilocks Reed–Solomon row extension on a GPU through
[MLX](https://github.com/ml-explore/mlx) custom kernels: Metal on Apple
silicon, and CUDA (written, tested on the host, not yet run on a CUDA
device). It is off unless `GH_GPU=on` is set at run time, and its proofs are
the CPU prover's bytes. `docs/gpu-prover.md` has the build steps, the
measurements and what the device does and does not speed up.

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
