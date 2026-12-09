# Folding one GordieHowe proof's own oracle

The 16-row code switch can also be applied to a single GH proof's committed witness
table. The effect depends on the size of that table and on the number of parent
columns opened at every switch. A short issued proof cannot be compressed simply by
running this switch over its original witness: the new transcript opens sixteen
full-width field elements per queried column and authenticates a new root at every
stage. The byte estimates below are for a **new** proof layout, not a transform of
already issued GH proof bytes.

## Security condition on the actual fold

For sixteen rows, the protocol uses four uniform field coordinates `γ`, with
weights `eq(γ,r)`. These sixteen coefficients are correlated. The proved AHIV22
interleaved-code theorem for sixteen *independent* uniform coefficients does not
bound this distribution. Its `4e < d` condition would in any case limit a rate-1/8
RS code to roughly 21.9% disagreements. [The Lean bridge](../../formal/GordieHowe/ProofSystem/Folding/InterleavedReduction.lean)
states this independent-weight result as an auxiliary comparison.

The relevant route for the actual four-coordinate fold is FlashProve Lemma A.24:
apply an exact correlated-agreement certificate to each of four successive affine
folds. Its full list/OOD argument handles radii beyond unique decoding. At the
40% rate-1/8 setting here, unique decoding suffices for nearby-table identity;
any prescribed OOD claims still have to be transported. The repository already
proves a Johnson-radius line certificate and an exact-set affine agreement theorem.
The new [vector-line lemma](../../formal/GordieHowe/ProofSystem/Folding/FoldedCodeLine.lean)
lifts such a certificate to a table by taking a union over its remaining rows.
The [four-fold theorem](../../formal/GordieHowe/ProofSystem/Folding/FoldedCodeMLE.lean)
then proves that a parent table with no common `n-e`-column codeword
explanation has at most `15n|F|³` good tuples among the `|F|⁴` actual MLE
challenge tuples. Its factor `8 + 4 + 2 + 1 = 15` pays one certificate per
remaining scalar row at each fold, instead of FlashProve's tighter factor `4`
from vector MCA. The theorem allows the nearby child candidate to depend on
the entire challenge tuple. Constraint transport, near-parent child matching,
and the ROM extractor remain separate obligations.

For a rate-1/8 code, `d = n-k+1` and the unique-decoding condition is
`2e < d`. Thus `e = floor(0.40n)` is **inside** the unique-decoding radius.
The local line certificate has an unconditional `B = n` exception bound at this
radius. The proved four-step union contributes at most `15n/|F|` for one
switch, before column sampling, OOD, binding, and composition. At the first narrow
stage (`n = 16,384`, `|F| = 2^128`), this is about `2^-110.1`; at the first wide
stage (`n = 8,192`, `|F| = 2^256`), about `2^-239.1`. Both miss the respective
123- and 251-bit application targets before other errors are added. Even a
certificate count `B = 3` would give `15B/|F|` above either target. More
independent checks, a larger challenge field, or a sharper analysis are required
to claim those targets. No choice of `q` fixes this challenge term.

The column query term is separate. If a fixed disclosed child differs on at
least `e+1` of `n` parent columns, `q` distinct uniform queries miss it with
probability exactly `choose(n-e-1,q)/choose(n,q)`. This requires the child and
authenticated parent root to be fixed before the query draw. The discrepancy
bound is a conclusion of proximity and the child-decider argument, not a free
assumption about a malicious parent.

## One-proof wire examples

The following reproduces `folding_wire` in [estimate.py](estimate.py) on the
measured binary cells of one 150-compression SHA-256 circuit. Each stage has
16 rows, next-power-of-two `n >= 8 ceil(cells/16)`, full-width column openings,
one root, 44 field elements of OOD/sumcheck allowance, and an explicit final
message. There is **no** 64/128 KiB front-end allowance in these numbers. The
`0.40` and `0.20` rows set `q = ceil((target+8)/-log2(1-δ))`, as in the payment
model; the `0.20` choice is illustrative of the AHIV22 quarter-distance
regime, while the `0.40` choice needs the actual multilinear certificate.
`Multi` uses the model's expected shared Merkle path size, rounded once per
tree. All sizes are bytes.

| Profile | Existing proof | Cells | δ | q | Stages | Independent paths | Multi | Encoded traffic |
|---|---:|---:|---:|---:|---:|---:|---:|
| V1 narrow | 131,038 | 28,708 | .40 | 178 | 3 | 258,848 | 153,312 | 4,472,832 |
| V1 narrow | 131,038 | 28,708 | .20 | 407 | 3 | 551,968 | 298,624 | 4,472,832 |
| V2 classical | 58,724 | 28,850 | .40 | 178 | 3 | 258,848 | 153,312 | 4,472,832 |
| V2 classical | 58,724 | 28,850 | .20 | 407 | 3 | 551,968 | 298,624 | 4,472,832 |
| V1 wide | 316,038 | 14,721 | .40 | 352 | 2 | 736,928 | 435,344 | 4,456,448 |
| V1 wide | 316,038 | 14,721 | .20 | 805 | 2 | 1,402,576 | 782,176 | 4,456,448 |
| V2 wide | 126,628 | 14,701 | .40 | 352 | 2 | 736,928 | 435,344 | 4,456,448 |
| V2 wide | 126,628 | 14,701 | .20 | 805 | 2 | 1,402,576 | 782,176 | 4,456,448 |

At the V2 classical first stage, the full column payload alone is
`178 × 16 × 16 = 45,568` bytes at `.40`, or `407 × 16 × 16 = 104,192`
bytes at `.20`. At V2 wide it is `352 × 16 × 32 = 180,224` bytes or
`805 × 16 × 32 = 412,160` bytes. Thus the more conservative query-only
case already exceeds the entire measured V2 proof in its **first stage**,
before paths or the rest of GH. For larger witness tables the stage count grows
only logarithmically, so the same layout can become attractive when a large
oracle or many proofs share each opening; one small GH proof is not that case.

The binary-cell count is a calibration-circuit size, not an inventory of all
real GH oracle groups, masks, mixed fields, and phase commitments. A precise
one-proof comparison needs the pinned proof format's actual group sizes and
query schedule. The 16-bit binary encoder supports these example first-stage
domains (`16,384` and `8,192`), while the large outer-aggregation model often
requires larger domains and a new encoder.

### Signed wallet transcript hash cost

The signed V2 GKR event lists have public write lengths even though their
field bytes are private. A successful native branch replay has exactly the
challenge-prefix lengths computed from those event lists. Its first GKR hash
input contains the inherited private fork prefix, a zero field, and a typed
public zero byte string. The A and H zero strings are respectively 273,137
and 67,996 bytes. With the signed fixture's main fork prefix, the first GKR
hash inputs are 298,750 and 93,603 bytes, so a 64 KiB transcript capacity
does not cover either branch. Of their complete SHA input blocks, 4,266 and
1,061 lie wholly inside the zero strings. Their incoming SHA states still
depend on private transcript bytes. [Checked native length and content
schedule](../../formal/GordieHowe/ProofSystem/Folding/V2WalletWireLengthSchedule.lean)

The checked event ledger charges a growing prefix's complete blocks once,
then one or two FIPS close blocks at each challenge, plus the final branch
digest close. It gives A batch 39 blocks, A GKR 4,736, H batch 67, and H GKR
1,481. The signed main prefix through the fork contributes 398 complete
blocks and three earlier close blocks; the A/H root challenge points add 4/16
blocks. These modeled transcript segments total **6,744 SHA compressions**.
The native verifier measurement is 7,210 non-Merkle compressions, leaving
466 from other native roles still to reconcile in a complete packet circuit.
The measurement's 2,204 Merkle compressions are separate, so none of these
6,744 are added to its 9,414 total. [Sequential block equations](../../formal/GordieHowe/ProofSystem/Folding/V2SHA256BlockBudget.lean)

A reproducible structural counter for the actual Lean Boolean gate
constructors finds 144,212 reachable gate equations in one SHA compressor
and 232,002 in one Keccak-f[1600] permutation. The finite circuit allocates
one further `Option` sentinel per separately indexed copy, giving 144,213 and
232,003 cells. Thus the 9,414 measured SHA calls alone would allocate about
1.358 billion cells in this literal bit-gate layout, before tape routing,
padding, branch selection, or cSHAKE absorb links. The earlier packed binary
field estimate uses a different compiler representation and cannot be
substituted for this count. A connected block-indexed Lean system constrains
each compressor's 256 start bits to SHA IV or the previous compressor's
output, with exactly `B × (E + 256)` equations for `B` emitted blocks and
`E` local SHA gate equations. [Structural counter](hash_dag_costs.py) ·
[checked state links](../../formal/GordieHowe/ProofSystem/Folding/V2SHA256BlockBudget.lean)

## Security and deployment scope

### Issued V2 verifier front end

`V2ResponseCells` connects the issued H and Z bytes to the inputs of both
interpolations. Its quadratic equations enforce Boolean byte bits, native
field packing, zero inactive lanes and both projection residuals at one shared
lane point. In the unmasked outer GKR proof, the prover discloses the two
product factors for each layer before batching. Three linear checks tie both
factors and their product to coordinates of the same committed message.
Working backwards through the switch chain then gives the layered circuit's
source relation outside the identified GKR and switch events.
[Response cells](../../formal/GordieHowe/ProofSystem/Folding/V2ResponseCells.lean) · [GKR reduction](../../formal/GordieHowe/ProofSystem/Folding/UnmaskedGKR.lean)

The native field-packing instances are now proved. `V2ResponseCells.gf128FieldPack`
derives every GF(2^128) canonical byte bit from the native `ofCoords` codec and
reconstructs the polynomial-basis element. `V2ResponseGold2.fieldPack` derives
the two canonical Goldilocks² 64-bit coordinates from its actual 16-byte codec
and reconstructs each coordinate separately. The signed ROM payment's
cross-field source is also explicit: `V2PaymentCrossing.bitsAgree_iff_shared`
specializes the GH MAC `BitsAgree` conclusion to its emulated ML-DSA source,
GF(2^128) H domain, Goldilocks² A domain, and ROM chunking. Its one Boolean
tape supplies both fields' actual `w1` and challenge crossing cells; the
`flattened_copy` theorem gives the bitwise source copy. The MAC lowering and
its soundness must supply `BitsAgree` for the compiled wallet program.

Both field branches parse one issued wallet packet. The opening replay draws
its row-batching coefficients on the native transcript, rebuilds both omitted
rows, selects distinct columns from the bounded cSHAKE stream, authenticates
the original compressed Merkle paths and checks the joint seal. On every low-row
tape, Newton interpolation gives the same H values as the polynomial used by
the projection. For a fixed rejected tuple of 256 wallets and fixed tapes,
the joint projection contributes at most `8/2^255` with the 32-byte outer
fields. The statement takes the earlier deterministic domain reductions as
inputs. A concrete outer wallet circuit still needs their complete arithmetic,
byte-level connections to the hash gates and a certificate for the resulting
source circuit. The signed inner circuit verifies ML-DSA once per wallet.
[Signed openings](../../formal/GordieHowe/ProofSystem/Folding/V2SignedOpeningPair.lean) · [Interpolation proof](../../formal/GordieHowe/ProofSystem/Folding/V2Newton.lean)

The algebraic and finite counting statements are interactive: parent rows are
bound, `γ` is sampled, child data are bound, and only then are parent columns
sampled. Fiat–Shamir in the classical ROM needs a reduction for the actual
transcript, binding hash, query sampler and adversarial grinding. The QROM needs
a separate quantum-accessible extraction/composition proof; the classical
counting bounds alone do not provide one. Outer specialization amortizes
common linear maps across issued proofs. For the signed-wallet relation the
outer prover checks acceptance of each inner proof for its ordered public
statement. A ledger that requires the exact mempool packets must also bind a
public digest of those ordered packets.
