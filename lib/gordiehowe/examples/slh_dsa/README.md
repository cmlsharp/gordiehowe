# SLH-DSA proof of possession

The prover holds a valid SLH-DSA signature (FIPS 205, pure mode) on a hidden
message under a public key and a public context. The proof reveals neither the
signature nor the message. The lengths of the message and the context are
public. Two parameter sets are supported, SLH-DSA-SHA2-128s and
SLH-DSA-SHAKE-128s.

There is no machine-checked theorem for this statement.

## Files

- `slh_dsa.h` declares the statement. `Possession<P>` is the proof of
  possession alone, and `assert_signature` states the verification of values
  that a larger relation declares.
- `verification.h` is the verification algorithm. It is written once and runs
  on circuit values and, in the tests, on plain bits.
- `sha256.h` is the SHA-256 compression as constraints. SHAKE256 is the
  library's (`../../lib/keccak.h`).
- `slh_dsa_params.h` holds the parameter sets and the sizes that follow from
  them.
- `slh_dsa_testing.h` holds OpenSSL's signer and hashes for the tests and the
  bench.

## What is proved

The relation hashes the randomizer, the key, the context and the message,
and reads the FORS digits, the tree address and the leaf index from the
digest. It then rebuilds the 14 FORS roots and the 7 XMSS layers, with the
Winternitz checksum of each layer, and equates the last root to the key's.
For a 32-byte message and no context this takes 3,999 SHA-256 compressions
with SHA2-128s and 3,959 Keccak-f permutations with SHAKE-128s.

- **The Winternitz chains.** The step at which a chain starts would reveal part
  of the signed digest, so the relation proves all 15 steps of every chain.
  The signature's block replaces the running value at the private step.
- **The Merkle paths.** Each step's left and right inputs are selected by a
  private bit, so the proof hides the leaf indices.
- **The shared seed block (SHA2-128s).** Every hash after the message's starts
  with the same 64-byte block, the padded `PK.seed`. Its compression is proved
  once, and the other hashes continue from its output.

## Another parameter set

`Parameters` holds a set's constants, and `kParameterSets` lists the sets. The
128f sets need new constants and, for SHA2, a second block of the mask
generation function. The larger SHA2 sets also need SHA-512.

## Build and run

The tests and the bench need OpenSSL 3.5 or later, which the development shell
provides.

```sh
nix develop -c build/bench/slh_dsa_bench bench --variant SLH-DSA-SHAKE-128s --profile v2 --reps 3
nix develop -c ctest --test-dir build -R SLHDSA --output-on-failure
```

The bench runs at the field profiles `v2`, `v2q`, `narrow` and `wide`.
