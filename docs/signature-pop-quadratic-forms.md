# Deferred experiment for quadratic signature checks

This is a design note for UOV, MAYO, SNOVA and QR-UOV. The current systems still commit both `map.forms` and `map.products`. The matrix optimizations in [the implementation](signature-pop.md) are compatible with either design.

## Where the proof bytes go

For one packed group `g`, write the check as

```
W_g = C_g s + L_g λ
sum_i s_i W_g[i] = T_g
```

The public key determines `C_g`. Only MAYO has the extra term, with `λ` derived from its private AES stream. For QR-UOV, `T_g` packs the hash targets plus 127 times the bounded quotients. The signature vector has length `N` after embedding in the proof field. With `G` groups, the current representation commits `GN` linear forms and `GN` products.

| Example at v2 | N | G | Forms and products together |
| --- | ---: | ---: | ---: |
| MAYO-5 | 1,848 | 5 | 18,480 |
| SNOVA-V-B | 1,350 | 5 | 13,500 |
| QR-UOV-1 L10 | 600 | 30 | 36,000 |
| QR-UOV-5 L3 | 411 | 53 | 43,566 |

These are field coordinates. The proof-size effect depends on the commitment layout, padding and the cost of any new sumcheck messages. QR-UOV-5 L3 is a good first measurement because few of its costs come from AES.

## Two experiments in order

1. Keep the checked forms and try removing only the product commitments. Express the row sum of products as an inner-product argument over existing commitments. Compare it with the current batch on exactly the same fixtures. Simply dropping the advice nodes has previously caused the compiler to reject the expression or choose a slower representation for UOV.
2. Investigate eliminating the form commitments too. After binding the inputs, targets, quotients and any AES output, sample independent group weights `a_g` and use the weighted sum of the equations. Pad the vector with zeros to a power of two. A degree-two sumcheck on the product of the multilinear extensions of `s` and `sum_g a_g W_g` reduces the sum to claims at a random point `r`. For the second evaluation, let `e` be the Boolean-hypercube equality weights at `r`. By linearity the claim is

```
<sum_g a_g C_g^T e, s> + <sum_g a_g L_g^T e, λ>.
```

Both coefficient vectors are public after the challenges. The transposes can use the same compact matrices as the current prover. This still costs the verifier a matrix pass. A smaller proof may come with a slower verifier.

## Conditions for proceeding

- Bind the system, profile, statement and all witness commitments that determine the residuals before deriving the group weights. Derive each round point after its polynomial. Specify domain separation, padding, degree checks and the final openings.
- Account separately for false group cancellation, every sumcheck round and the final evaluation checks under both profiles. Include the existing commitment and Fiat–Shamir error budgets. If one draw is insufficient, determine the repetitions or larger challenge space before claiming a saving.
- Give a zero-knowledge argument for the whole transcript. Raw partial sums, random-point evaluations of the signature and the hidden target can leak witness information. Use the existing masked evaluation machinery where justified and include any extra masking cost.
- Keep the byte parsers, subfield checks, message and salt constraints, MAC crossings and QR-UOV integer bounds. In particular, the public-key maps need the correct transpose even on full extension-field challenges.
- Before deployment, cover the new relation and transcript in the formal model. Compare dense and optimized evaluations, mutate each transcript stage and test invalid witnesses. Benchmark both relations at both profiles for proof bytes, key preparation, cold compilation, warm proof and verification times, and peak memory.
