# Native SQIsign arithmetic

## Wire encoding, 15 December 2026

The native relation now uses the system suffix `-native-v2`. Each field and subfield element occupies 41 little-endian bytes. Decoding zero-extends all 41 bytes and checks the result against `p`. This rejects `p`, larger encodings and either unused high bit. Sampling still uses rejection at the exact modulus bit length. The Montgomery representation and FFT arithmetic still use six 64-bit words.

Rebuild the system and regenerate native proofs. The 48-byte format in `-native-v1` has a different transcript. SQIsign public keys and signatures retain their reference encodings. See the [paired proof sizes](../analysis/signature-pop/README.md#performance-changes-on-15-december).

## Implementation, 14 December 2026

The default `sqisign-1` in `sigpop_bench` now uses the [level-1 SQIsign prime](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/sqisign_specification.pdf#page=97) `p = 3 * 2^324 - 1`. The same full verifier tape also runs as `sqisign-1-emulated`. Both take the original public key and issued signature. The binary domain still computes SHAKE256 and the MAC still binds the two domains' bits. Recompile the systems before generating or verifying proofs.

[Single-thread measurements and the benchmark protocol](../analysis/signature-pop/README.md#performance-changes-on-14-december) cover both profiles. On `icom` at `v2` with a public message the change took proving from 8.99 s to 3.78 s, verification from 1.92 s to 0.47 s and the proof from 2.83 MB to 0.62 MB. Peak resident memory during proving fell from 13,891 MiB to 1,713 MiB.

### Field and bounds

- [Fp326](../lib/algebra/fp326.h) uses six 64-bit words in Montgomery form. Adding the low limb times `p` cancels the low limb and adds 48 times that limb starting at bit 320. The first version used a 48-byte canonical encoding and rejection sampling at the modulus's actual bit length.
- [The encoder](../lib/algebra/reed_solomon_fp326.h) keeps Reed–Solomon symbols in the prime field. FFT convolution uses the extension with `i² = -1` and a root of order `2^31`. The two instantiations pair this field with the usual binary fields and transcript hashes. P-256 placement costs are estimates used for planning.
- No global bound width change was needed. The native relation bounds sums of absolute terms with checked 640-bit arithmetic. Interval propagation can return no interval for a full field element above its 300-bit cap. The normal MAC needs no square of `p`. The optional rescaled exponent link now reports overflow if its error estimate would require that square.

### Exact integer equations

[Native](../lib/gordiehowe/examples/sqisign/native.h) commits one field element per wire. Every equation is checked modulo `p`. A wire read as an integer is also recomposed from range-checked 12-bit digits. There are 17 digits for the bounded Euclidean scalars and slacks, and 28 for full-width integers. Public digits come from the verifier's key computation. For an encoding that feeds the hash, every digit equals the weighted sum of its individual bits.

Let `D` be the product sum minus the output of a constraint over the integers. At construction time the builder bounds its absolute value by summing the absolute monomial bounds. The ranges and term shifts all come from the public tape.

1. For `|D| < p`, the field equation suffices.
2. For larger bounds the builder requires `|D| < p B`, with `B = 2^24`. Compute `Dlo` from the low two digits of every integer, dropping shifts of two digits or more. The builder also requires `|Dlo| < 2048 B`. The prover supplies `k` in `[0,4096)` and the circuit checks `Dlo = (k - 2048) B` in the field. Both sides are small enough for this equality to hold over the integers. Thus `B` divides `D`. Since `p` is odd, `p B` divides `D`, forcing `D = 0`.
3. Construction fails if either required bound cannot be certified. There is no probabilistic batching of the tape's integer identities in the native path.

The native tests compare field products with OpenSSL and the SQIsign host representation, check the FFT root order, and attempt to substitute `p` for zero in an integer equality. The existing [completeness restrictions](signature-pop.md#sqisign) still apply. These are implementation checks. No Lean certificate or independent audit of this scheme is claimed.

### Emulated fallback

The fallback uses up to 1,024 constraint slots per group, with the coefficient bounds still limiting group size. The three-word multiplier used in the original `v2q` run had at most 192 bits of entropy. Drawing the later evaluation challenge twice cannot repair a collision in that earlier draw. [Multiplier](../lib/gordiehowe/examples/sqisign/r1cs.h) now uses three independent Goldilocks words at `v2` and four at `v2q`. It partitions each word into range-checked parts at both digit boundaries and bit 32. The two halves enforce canonicality, and every packed digit fits its radix. All digits together occupy at most 324 bits. Hence no two word vectors map to the same residue modulo `p`. For any one false group, fixing the other slots leaves at most one choice for a multiplier on a false equation. This gives error at most `1/p_G^3` or `1/p_G^4` for this draw under uniform sampling, where `p_G = 2^64 - 2^32 + 1`. The separate evaluation challenge still uses the compiler's amplifier.

## Original proposal

The following estimates and steps record the design before implementation. The decisions above supersede its assumptions about global bound widths, integer checks and scheme names.

## Why

The current relation emulates `F_p` inside the Goldilocks extension `Fp64G2`. Profiled on one thread of an AMD EPYC 9754 at `v2` (13 December 2026), almost all of its cost is the emulation.

| Item | Emulated now | Cause |
| --- | ---: | --- |
| Committed coordinates (domain A) | 4.17 M | each `F_p` wire is 24 digits of 14 bits |
| GKR terms | 64.6 M | mostly the lookup argument's fraction tree over 3.7 M range-checked digits |
| Late values in the proof | 3.67 MB of 4.22 MB | group quotients, carries and the carries' range digits, all drawn after `lambda` |
| Prove / verify | 7.8 s / 1.5 s | GKR 3.8 s, late phase 2.0 s, commitment 1.0 s |

On 13 December two changes to the emulated relation took the proof to 2.83 MB and restored the `2^-123` target: one-sided carries, and a second draw of the identities' challenge. At `v2` it now proves in 8.9 s and verifies in 1.9 s. The table above is from before those changes.

The verifier's tape has 153,784 `F_p` wires, 158,029 constraints (4,990 over the integers), 292,937 products and 8,399 bits (`circuit.h`). In the native field a wire is one committed coordinate, a product is a gate, and none of the digits, range lookups, multipliers, quotients or carries exist.

The field suits this.

- `p + 1 = 3 * 2^324`, so `F_{p^2}*` has a cyclic subgroup of order `2^325`. `F_p` itself has 2-adicity 1, so Reed–Solomon over `F_p` must evaluate in `F_{p^2}`. GH already does this for `F_p256` (`algebra/reed_solomon_p256.h`: an FFT convolution over `F_p256^2`, at a root of order `2^31`).
- `|F_p| ≈ 2^326`, so every sumcheck and identity round meets `2^-123` and `2^-251` with one draw. One field serves both `v2` and `v2q`.
- `p ≡ 3 mod 4`, so `F_{p^2} = F_p[i] / (i^2 + 1)`, as in the reference implementation. `-p^{-1} ≡ 1 mod 2^64`, so Montgomery reduction is cheap (the pattern of Longfellow's `Fp128Reduce`).

Related work: Cong, Lai and Levin prove isogeny-walk statements with generic proof systems and report them competitive ("Efficient Isogeny Proofs Using Generic Techniques", ACNS 2023, ePrint 2023/037). Neither that paper nor its follow-ups prove SQIsign's two-dimensional verifier. As far as I know, no prior work proves SQIsign verification; this is uncited.

## Expected gains (estimates, to be measured in step 0)

| Item | Emulated | Native, estimated |
| --- | ---: | ---: |
| Committed coordinates | 4.17 M | about 0.17 M (wires and bits) |
| GKR terms | 64.6 M | about 1–2 M (products of the tape's small linear forms) |
| Late values | 2.30 MB | about 0 |
| Proof | 2.83 MB | about 0.5–1 MB (Ligero over 41-byte elements) |
| Prove + verify | 10.7 s | about 3–5 s |

These numbers are uncertain because the per-operation costs move the other way. A 6-limb Montgomery multiplication costs about 20 times a `Fp64G2` multiplication; that ratio is an estimate, not a measurement. A committed coordinate (Reed–Solomon encoding over `F_{p^2}`, Merkle hashing of 41-byte elements) costs tens of microseconds instead of fractions of one. So 26 times fewer coordinates may buy only 2–3 times less time. The proof size should fall by more. The SQIsign agent's estimate, scaled from P-256 rates, was about 2 times faster at `v2` and 5 times at `v2q`; the gain is larger at `v2q` because the native field does not grow with the profile. Step 0 measures before any core change.

## Plan

### Step 0. Measure on a proxy, with no core changes (1–2 days)

GH already compiles systems over `F_p256` (`SetMdoc`: SHA-256, `GF(2^128)`, `F_p256`). Write a `NativeTape<F>` gadget that consumes `r1cs::Tape` over a generic prime-field domain. It commits each wire as one field element, states each mod-`p` constraint `sum_t A_t B_t - C = 0` as a native predicate, and places products in the GKR circuit or a degree-2 field batch, as the compiler chooses.

Instantiate it over `F_p256`. The constraints will not hold there, so prove with `require_satisfied = false`. Measure prove, verify, proof size and memory by phase for the full tape's shape, then scale field costs by about `(6/4)^2 = 2.25`.

Go on only if the projection is at most about half of today's prove-plus-verify time or proof size.

### Step 1. The field (1–2 days)

- `Fp326`: Longfellow's generic Montgomery field `Fp<6, true>` (`algebra/fp.h`; the same template reaches 9 limbs for P-521), or a dedicated reduction exploiting `-p^{-1} ≡ 1 mod 2^64`. Test it against OpenSSL `BN` and against `sqisign_host.h`'s own `F_p`.
- `RsSqi`: generalize `reed_solomon_p256.h` (about 60 lines) to a template over the base field and a root of unity, giving `ReedSolomonFactory<Fp326, FFTExtConvolutionFactory<Fp326, Fp2<Fp326>>>`. Use a root `omega` of order `2^k` in `F_{p^2}`, computed as `g^((p^2 - 1) / 2^k)` for a non-residue `g`. Any `k` up to 325 works; 2^31 suffices for every block size GH uses.

### Step 2. The compiler's bound type (2–4 days; shared core code)

`Bound` is a 640-bit `WideUint` capped at `2^300` (`core.h`: "a characteristic up to 2^256 (F_p256), its square, and sums of such products are exact"). `p` needs 326 bits and `p^2` 652, so both limits must rise.

- Widen `WideUint` to 1024 bits (16 limbs) and raise `kBoundCapBits` to 400. Eleven places name the cap or the width, in `core.h`, `linear.h` and `compiler/range.h`; the overflow checks (`bound_add`, `bound_mul`) and their messages follow.
- Exports print bounds in decimal (`plan_export.h`'s `bound_str`), so certificate formats need no change. The Lean side reads naturals of any size, but confirm it with the formal maintainers.
- Risk: compile time. Bound arithmetic runs in the range planner, interval propagation and the no-wrap checks. Measure the compile time of the largest systems (FAEST-128f: 4.5 min) before and after. If 16 limbs costs more than a few percent, make the width a property of the field set rather than global.
- Acceptance: every CTest passes, `scripts/regenerate_exports.py` gives byte-identical exports, and the compile digests change only through the source change.

### Step 3. Instantiation (1 day)

- Field sets `SetROMSqi = FieldSet<SHA256, GF2_128<>, Fp326>` and `SetQROMSqi = FieldSet<SHA384, GF2_256<>, Fp326>`. Add instantiation units `instantiations/{rom_sqi,qrom_sqi}__*.cc`, their entries in `GORDIEHOWE_INSTANCES` and the CMake set list.
- A parameter-set environment with `Fp326` as the odd field next to the existing ones (`param_sets.h`), and a domain profile using `RsSqi`.
- Placement rates for the new domain: start from `F_p256`'s scaled by the field-cost ratio, then measure with the existing rate tooling (`placement_rates_measured.h`).
- The crossing between the hash domain and the prime domain is the MAC gadget `mdoc` already uses for `GF(2^128)` and `F_p256` (`mac.h` handles characteristics beyond 128 bits).

### Step 4. The relation (3–5 days)

- `NativeTape<F>` from step 0, now over `Fp326`. The tape, `circuit.h` and `sqisign_host.h` are unchanged. `F_{p^2}` stays as pairs of `F_p` wires, so a product is three `F_p` products (Karatsuba) exactly as the tape already emits.
- **The main soundness obligation: integer meaning.** In the emulated domain every wire's 24 range-checked digits give it an integer in `[0, 2^336)`. Constraints over `Z` (the biscalar Euclid chain, the comparisons with slack wires, the canonical representatives) rely on that. In the native field a wire is a residue mod `p`.
  - Every wire whose integer value a constraint over `Z` reads needs an explicit range check (bits or lookups).
  - Every constraint over `Z` needs a no-wrap bound below `p / 2` computed from those ranges, replacing the group bound of `r1cs.h`.
  - Inventory the integer wires from the tape: the constraint kind already distinguishes mod-`p` from over-`Z`. Check that each one's two sides stay below `p / 2`. Products of two 198-bit scalars would not (396 bits); the agent reports the chain uses halving, subtraction and comparison only, which must be confirmed.
- The hash domain, the statement, the witness format, the negative cases and the completeness restrictions stay as they are. Register a second scheme, `sqisign-1-native`, with its own memory need, and keep `sqisign-1` for comparison.

### Step 5. Validation and measurement (1–2 days)

- `sigpop_bench --check` at `v2` and `v2q` (the reference-accepted bit-197 malleable signatures must still prove). Run the tamper suite of `sqisign_bench` adapted to native values, and the host and tape checks on the 100 KATs.
- Per-phase memory and timing on `icom`, one and four threads, one process per scheme.

## Decisions to make

1. Widen `Bound` globally (simpler) or per field set (more invasive)? Step 2's compile-time measurement should decide; I would start global.
2. Keep the emulated relation alongside the native one? I recommend keeping it: it is the only option on field sets without `Fp326`, and it is the baseline.
3. Step 2 touches code that feeds the Lean certificates. Someone who owns `formal/` should confirm that a new prime field needs no new Lean instance beyond what `F_p256` already has.

## Independent of the field: committing late values

This applies to every GH system with many challenge-dependent values, not only SQIsign. Today a late value travels in the proof masked by a committed pad, one field element each (`lowering.h`, `mac.h`). A second Ligero commitment round for late values would replace about `n` sent elements by about `sqrt(n)` opened ones. For SQIsign's 287 thousand late elements (after the carry fix) that is roughly 2.3 MB down to a few hundred KB; that figure is an estimate. It changes the proof system and its formalization, so it is a separate design.
