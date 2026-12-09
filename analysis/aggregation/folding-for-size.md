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

## Security and deployment scope

### Issued V2 verifier front end

The Lean front end now has three bounded pieces. `V2ResponseReplay` decodes the
native-order, raw canonical H and Z response fields at fixed byte offsets,
extracts E from Z's suffix, and executes the two ordered degree-`<block`
extensions. `V2ResponseCells` assigns one finite cell family to the response
byte bits and both E/H input and output tables. Its `QuadraticSystem` enforces
Boolean bits, linear byte packing into active input cells, zero inputs on
inactive lanes, and both projection residuals at **one shared lane point**.
The proved readout lemmas recover exactly those equations. An explicit honest
assignment satisfies all its equations; more generally, any ordered proof
table whose H and Z arrays pass the strict parser has one assignment with both
sites and the original byte-bit cells tied together. `GKRClaims` converts
the resulting GKR terminal affine rows to 16-row switch claims and, with the
separately checked product-pad equations, derives the actual source GKR output
claim. Its chain theorem reaches the non-linear relation of any checked GH
layered circuit outside the explicitly identified GKR challenge flips.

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

The remaining front-end bridge has specific inputs. The `ParsedBitAgreement`
copy relation must be implemented by
gates reading the **same issued proof bytes** as the strict V2 parser, including
the full proof prefix, suffix, and variable-length column/path section. The
V2 index sampler must be tied to the bounded Fiat–Shamir stream and its
distinct-column order. Finally, the compiled source circuit needs checked
gates for the remaining sumcheck arithmetic, row reconstruction, H's
`batch_solve`, Merkle authentication, transcript hash, wallet signatures, and
all rejection branches. No exported source-to-gate certificate for that whole
issued-wallet verifier is presently identified. The current cell system proves
its two interpolation sites and byte packing interface; it does not assert
native wallet acceptance or a ROM/QROM theorem for the whole outer verifier.

The algebraic and finite counting statements are interactive: parent rows are
bound, `γ` is sampled, child data are bound, and only then are parent columns
sampled. Fiat–Shamir in the classical ROM needs a reduction for the actual
transcript, binding hash, query sampler and adversarial grinding. The QROM needs
a separate quantum-accessible extraction/composition proof; the classical
counting bounds alone do not provide one. Outer specialization of verifier
traces may amortize common linear maps across *issued* proofs, but it does not
change the single-proof column payload above. An outer proof still must enforce
all verifier and signature checks and bind the same issued bytes required by
the ledger.
