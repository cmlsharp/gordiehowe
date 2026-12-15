# Smaller standalone wallet aggregates

The `--compact-switch` option shrinks the common proof attached to a block of signed V2 ROM wallets. The complete eight-wallet packet fell from **1,527,240 to 1,383,672 bytes**. The original wallets totaled 1,013,120 bytes, so the aggregate still adds 370,552 bytes. The separate 256-wallet interpolation experiment covers only one component of verification.

## What the verifier receives

For `private-leaves`, the verifier needs the ordered payment statements, the public program and policy, and the packet. It reconstructs the public wallet data, replays the native reductions and authenticates the public columns and Merkle paths. The common proof binds the omitted binary columns to their replacement digests and checks the missing column equations. In the leaf-only variant the public replay uses placeholders and the circuit proves the affine corrections. The packet backend also models the wallet byte tape. Both variants leave most wallet data visible.

The table counts **every byte of the packet**, including the disclosed wallet data, headers, replacement digests, and common proof. It excludes the same external statements on both sides. All runs hid one H column per wallet. The comparison uses the existing variable-query schedule at minimum expansion eight with short terminal columns, a tighter baseline than the old fixed 178-query profile. Both runs permit at most 4,096 terminal cells per field.

| Standalone workload | Original wallets | Previous packet | Compact packet | Reduction | Previous outer proof | Compact outer proof |
|---|---:|---:|---:|---:|---:|---:|
| One archived wallet, leaf only | 126,828 | 531,578 | 318,320 | 40.1% | 405,568 | 192,310 |
| Two archived wallets, leaf only | 253,784 | 685,788 | 495,520 | 27.7% | 433,664 | 243,396 |
| Eight issued wallets, leaf only | 1,013,120 | 1,527,240 | 1,383,672 | 9.4% | 520,832 | 377,264 |
| One archived wallet, packet backend | 126,828 | 870,490 | 671,574 | 22.9% | 744,480 | 545,564 |

At minimum expansion 16 the previous packets for one and two archived wallets and the packet backend were 531,482, 682,524 and 848,986 bytes. [Measurements and proof digests](compact-switch.csv) include both comparisons. The eight-wallet comparison used one thread, seed 41, identical ordered statements and matching individual proof digests. A separate verifier process read the short packet using just the statement file and policy.

For eight wallets the eight omissions remove 7,312 bytes. Replacement digests, headers and framing add back 600 bytes. That leaves **1,006,408 bytes before the common proof**. Breaking even with the inputs would require a common proof of at most 6,712 bytes at this cut. A larger gain requires moving more of the wallet verifier into the shared proof per byte of working memory.

## How the compact switch works

1. The [public schedule](../../lib/gordiehowe/folding/quadratic_aggregate.h) chooses a power-of-two row count per stage. The first commitment reads consecutive tape cells into a polynomial. A localized group of wide wallet elements then affects only a few rows of an otherwise Boolean SHA trace. The prover and verifier apply the same permutation to the linear form and its input. The GKR wiring still addresses the original tape.
2. The [binary source grid](../../lib/gordiehowe/folding/switch_domain.h) uses distinct points in GF(2^16) for up to 65,536 coordinates and GF(2^32) above that. The odd grid uses the Goldilocks base field. Interpolating subfield values on subfield points stays in the subfield. Both branches continue to sample challenges in their original 32-byte fields.
3. A [two-bit tag per source entry](../../lib/gordiehowe/folding/switch_packing.h) selects zero, a grid-field element, a 16-byte wallet-field element, or the full 32-byte element. The verifier rejects nonminimal tags and noncanonical limbs. It expands the entries before hashing the column. The omitted terminal entry has tag zero and is recovered from the folded evaluation. There is no truncation of elements or digests.
4. After the first fold, full-width entries dominate. The [recursive switch](../../lib/gordiehowe/folding/recursive_switch.h) uses eight or four rows per later commitment. A stage with $r$ rows uses $\log_2 r$ quadratic sumcheck rounds, then places its $k$ folded values in the next table with zero padding. The last child uses at most 1,024 cells or the caller's lower cap. The program pin binds the new domain tag, query target, grids and heights. The standalone version byte also selects the compact profile. Existing encodings remain available.

### Soundness scope

The sampler uses distinct columns without replacement. For $g=n-\lfloor(n-k)/2\rfloor$, the first $q$ satisfying $\binom{g}{q}/\binom{n}{q} \le (3/5)^{186}$ suffices for the missed-column term under the same unique-decoding radius rule. Both branches together permit at most 32 queried stages. The union bound is at most $32(3/5)^{186} < (3/5)^{178}$. This calculation covers **only the missed-column term**. Variable heights change the number of fold events and transcript rounds. The existing fixed-height Lean proofs have not been extended to this profile. Treat it as experimental.

The [independent Python verifier](check_signed_private_outer.py) replayed 87 draws, both GKR reductions, bit reconciliation, every switch target, and 267 terminal equations on the 192,310-byte one-wallet outer proof. The [source checker](check_signed_private_program.py) compared all 784,502 binary equations and 3,051,918 ordered corners to the native SHA and wallet rows. These are implementation checks.

## RAM budget

The compact producer rejects a projected peak above **256,000,000,000 bytes**. The estimate counts both field programs, sparse wiring terms, gate equality tables, input and fold vectors, all committed codewords and Merkle nodes, and scratch space for up to 16 independent transforms. It adds 25% headroom and 8 GB for replay, auxiliary tables and runtime. Some of these allocations have disjoint lifetimes. The check applies to the projected cost of native workloads. It does not enforce an operating-system memory limit. Compilation is excluded from the estimate. Peak resident measurements cover the benchmark process including its one-time wallet preparation.

| Compact workload | Projected GB | Measured peak GB |
|---|---:|---:|
| One archived wallet, leaf only | 9.48 | 1.77 |
| Two archived wallets, leaf only | 10.63 | 2.37 |
| Eight issued wallets, leaf only | 20.15 | 8.21 |
| One archived wallet, packet backend | 12.90 | 3.49 |
| 256 issued wallets, interpolation only | 17.42 | 6.62 |

Before expanding the program the producer checks the SHA portion alone, using gate and corner counts from one reusable leaf shape. For 256 wallets with one private H column apiece, the planner charges 289.64 GB on arm64 for this part alone, including reserves. Each SHA trace contributes 776,966 gates and 3,022,956 corners. This figure depends on the native data structures and the planning allowances. **This two-field backend is excluded at that scale.** The [native H circuit](issued-native-h.md) fits the same block in memory by using groups of 16 wallets. The earlier complete-wallet model in the [article](folding-and-aggregation.pdf) is a wire-size projection. Its encoded-write totals measure traffic, and it has no demonstrated implementation under this RAM ceiling.

## Separate interpolation experiment

The `rs --prove-endpoints` driver proves four Reed–Solomon interpolation checks for 256 issued wallets. The verifier receives independently authenticated trace roots from native wallet replay. The proof shrank from **894,752 to 673,196 bytes** (24.8%). This measurement omits the public authentication work, payment-verifier checks outside the four sites, and the wallet data needed to produce the roots. It cannot be quoted as a complete 256-payment proof size.

## Reproduction

Measurements used macOS arm64, a 12-core M2 Pro with 32 GiB RAM and Clang 21.1.8. Follow the [Release build instructions](native-performance.md#reproduction) and run these commands from the repository root. The input comparison uses the same wallet generation mode in both runs. `--seed` is for reproducibility in this benchmark.

```sh
export GH_ROUND_TARGET=246 GH_THREADS=single
bench=build/bench/aggregation_issued_bench
out=$(mktemp -d)
for mode in previous compact; do
  if [ "$mode" = previous ]; then
    set -- --rate-denominator 8 --omit-terminal-coordinate
  else
    set -- --compact-switch
  fi
  "$bench" private-leaves --profile v2 --lanes 8 --seed 41 --leaf-only \
    --terminal-cells 4096 --reps 1 "$@" --proof-out "$out/$mode.bin" \
    --statements-out "$out/$mode.st" > "$out/$mode.log"
  grep GH_PROOF_DIGEST "$out/$mode.log" > "$out/$mode.inputs"
  grep ISSUED_ "$out/$mode.log"
done
cmp "$out/previous.inputs" "$out/compact.inputs"
cmp "$out/previous.st" "$out/compact.st"
"$bench" private-leaves --profile v2 --leaf-only --compact-switch \
  --verify-in "$out/compact.bin" --statements-in "$out/previous.st"
```

The archived rows and the separate RS measurement used `GH_THREADS=multi`, with up to 12 threads. For the two-wallet run list both fixture paths and concatenate the two statement files as in the [original benchmark](native-performance.md#reproduction). For the packet backend omit `--leaf-only`. To reproduce the older variable-query rows replace `--compact-switch` with `--rate-denominator 8 --omit-terminal-coordinate` or use 16 in place of 8.

```sh
export GH_THREADS=multi
first="$PWD/analysis/fixtures/signed-v2-seed41"
printf '%s\n' "$first.proof" > "$out/wallets.txt"
"$bench" private-leaves --profile v2 --compact-switch --leaf-only \
  --wallet-list "$out/wallets.txt" --statements-in "$first.statement" \
  --proof-out "$out/one.bin" --reps 1
"$bench" private-leaves --profile v2 --compact-switch --leaf-only \
  --verify-in "$out/one.bin" --statements-in "$first.statement" \
  --program-out "$out/one.program"
pin=885d148da9e015e509b7b3018d90c002a68ee558043d9c27bf2887a5a64a07b3
python3 analysis/aggregation/check_signed_private_outer.py "$out/one.program" \
  "$pin" "$out/one.bin" "$first.statement" --check-algebra
GH_AGGREGATE_LEAF_TRACE_OUT="$out/leaf.trace" ctest --test-dir build \
  -R '^AggregateNativeTrace.CompleteBinaryWalletLeaf$'
python3 analysis/aggregation/check_signed_private_program.py --program "$out/one.program" \
  --pin "$pin" --sha-trace "$out/leaf.trace" --packet "$out/one.bin"

"$bench" rs --profile v2 --lanes 256 --seed 41 --prove-endpoints \
  --terminal-cells 4096 --compact-switch --reps 1 --proof-out "$out/rs.bin"
```
