# Folding SHAKE calls along a private SLH-DSA path

The [two-page note](slh-dsa-gordiehowe.pdf) covers the full signature and the path experiment. A single folded relation verified all nine calls of an XMSS authentication path and, separately, all fifteen slots of a WOTS+ chain. Both component proofs became larger and slower. The ordinary GH verifier already checks many Boolean multiplications together. Explicitly proving the cross-products created by a fold can cost more than those multiplications. [Full signature circuit and checkpoint measurements](../../lib/gordiehowe/examples/slh_dsa/README.md)

## Which relation is folded?

Both components use FIPS 205 SHAKE-128s with a public seed, a public address prefix and a public 16-byte endpoint. The WOTS+ witness contains a 16-byte signature block and a 4-bit starting digit. The circuit inserts the block at that digit and uses the proper address for every step. The XMSS witness contains a leaf, nine sibling nodes and a 9-bit index. The same index determines both the child order and the parent address at each level. In a full signing circuit the surrounding computation must supply these endpoints and addresses. The timing rows below are for the two components in isolation. [Program](../../lib/gordiehowe/examples/slh_dsa/slh_shake_path_bench.cc) · [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205)

## Why one check enforces every original multiplication

Arrange up to $k=16$ neighboring SHAKE calls side by side. At any given round and bit position, write its nonlinear Keccak step as $a_i b_i=c_i$, with the affine operations and the round constant absorbed into the operands and output. Interpolate the three columns at distinct points $x_i$ of $K=\mathbb F_{2^s}$, obtaining polynomials $A,B,C$ of degree at most $k-1$. We use the smallest of $s=1,2,4$ that holds the group. The private correction $Q$ has degree at most $k-2$. The circuit checks

$$
A(\theta) B(\theta)-C(\theta)=Z(\theta) Q(\theta),
\qquad Z(X)=\prod_i(X-x_i).
$$

Each input and output bit is checked by GH. Each coefficient of $Q$ is also constrained to $K$ by a decomposition into $s$ committed bits. The residual is thus a polynomial over $K$ of degree at most $2k-2$. We take $\theta$ to be a polynomial-basis generator of $\mathbb F_{2^{128}}$. Its degree over $K$ is $128/s>2k-2$, so a zero at $\theta$ makes the residual identically zero. At each $x_i$ this gives the original multiplication. Conversely, valid rounds give an exact quotient on division by $Z$. The public evaluation point therefore costs no extra soundness error. Fresh GH proof randomness hides the round states and corrections. The path wiring and SHAKE padding are enforced in the same proof. An end-to-end Lean equivalence theorem for this circuit and FIPS 205 remains open. [Implementation](../../lib/gordiehowe/examples/slh_dsa/shake_path_fold.h)

## What did it cost?

Each entry is the separate median of five proofs from one Release process with one prover thread. Width one uses the existing batched Keccak gadget. Compilation is a separate column. Proving includes external trace and quotient assembly, GH witness generation, commitment and serialization. Component verification uses a prepared public statement. Both machines used the same V2 classical parameters and executable code, with LLVM 21.1.8. [M2 Pro trials](path-fold-m2-pro.csv) · [M1 Max trials](path-fold-m1-max.csv)

| Machine | Path | Group width | Raw correction (bytes) | Proof (bytes) | Prove (ms) | Verify (ms) | Compile (s) |
|---|---|---:|---:|---:|---:|---:|---:|
| M2 Pro | XMSS | 1 | 0 | 25,504 | 5.47 | 1.60 | 1.01 |
| M2 Pro | XMSS | 2 | 19,200 | 30,064 | 112.52 | 41.02 | 6.91 |
| M2 Pro | XMSS | 4 | 57,600 | 34,960 | 127.55 | 48.36 | 10.49 |
| M2 Pro | XMSS | 8 | 134,400 | 42,178 | 175.75 | 71.15 | 44.43 |
| M2 Pro | XMSS | 9 | 153,600 | 44,484 | 198.26 | 80.13 | 70.65 |
| M2 Pro | WOTS+ | 1 | 0 | 32,096 | 8.91 | 2.60 | 1.15 |
| M2 Pro | WOTS+ | 2 | 33,600 | 36,338 | 227.54 | 88.40 | 26.31 |
| M2 Pro | WOTS+ | 4 | 105,600 | 42,658 | 251.01 | 98.48 | 44.59 |
| M1 Max | WOTS+ | 1 | 0 | 32,064 | 8.80 | 2.70 | 1.15 |
| M1 Max | WOTS+ | 15 | 268,800 | 54,004 | 285.78 | 98.18 | 197.88 |

One $k$-call group adds $s(k-1)$ private correction bits per round and position. SHAKE has 24 rounds and 1,600 positions, so nine calls require $32\cdot24\cdot1600/8=153{,}600$ raw bytes. GH compresses that witness into the proof. The representation also retains the original round states and replaces bit products with extension-field arithmetic. All three effects matter in the timing. The M2 Pro processes for WOTS+ widths 8 and 15 were killed before producing trials. The matched width-1 and width-15 runs on the M1 Max completed, with 16.35 GiB maximum resident size at width 15. A full signature with path folding has yet to be benchmarked.

## Reproduction

```sh
cmake -S lib -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --target slh_shake_path_bench -j 2
ctest --test-dir build -j 1 -R '^SlhDsa\.PathFold\.' --output-on-failure
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/slh_shake_path_bench xmss 9 5 --check
GH_THREADS=single GH_ROUND_TARGET=246 build/bench/slh_shake_path_bench wots 15 5 --check
```

The tests compare honest endpoints to OpenSSL SHAKE256, include the extreme digits 0 and 15 and indices 0 and 511, and try changing the proof and public endpoint. Two additional tests change a private quotient bit or disconnect a middle hash input. The latter recomputes all later hashes and supplies the matching altered endpoint, so rejection specifically exercises the path wiring. The two full-width runs also passed these checks.
