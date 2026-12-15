# Native folding and aggregation performance

On one thread, the V2 prover ran **1.37–1.79× faster** and the verifier ran **1.90–2.64× faster** across four workloads. The first saved output for every workload matched revision `764aeec6` byte for byte in both thread modes. These changes preserve the protocol, proof encoding and query schedules.

## Timings

Each cell gives the median **prove / verify** wall time in milliseconds. The runs used a 12-core Apple M2 Pro with 32 GiB of memory, macOS arm64 and Clang 21.1.8 in Release mode (`-O3 -DNDEBUG -mcpu=apple-m1 -march=armv8-a+crypto`). The baseline and the first optimized column use `GH_THREADS=single`. The last column uses `GH_THREADS=multi` with 12 cores available. Outer commitments with at least 4,096 columns can parallelize row encoding, column hashes and Merkle tree construction. Verification stays serial.

| V2 ROM workload | Trials per build and mode | Output bytes | Baseline, 1 thread | Optimized, 1 thread | Optimized, up to 12 threads |
|---|---:|---:|---:|---:|---:|
| One archived wallet, leaf only, minimum expansion 8 | 5 | 531,578 | 1,646.8 / 534.8 | 1,008.2 / 256.4 | 590.1 / 258.7 |
| Two archived wallets, leaf only | 5 | 768,028 | 3,444.9 / 1,144.5 | 2,094.6 / 513.4 | 1,191.2 / 518.7 |
| One archived wallet, packet backend | 3 | 951,898 | 6,507.9 / 1,778.6 | 3,639.7 / 937.1 | 2,171.5 / 931.8 |
| 256 issued wallets, four RS interpolation sites | 3 | 894,752 | 10,838.8 / 2,216.6 | 7,909.6 / 838.6 | 2,936.2 / 835.5 |

[All 48 trials](native-performance.csv) used a terminal cap of 4,096 cells and omitted one coordinate per terminal column. In the CSV, `rate_denominator=0` denotes the fixed schedule of up to 178 distinct queries per stage. The first workload uses the radius-based query count. Timings exclude one-time compilation.

The first three rows measure standalone packets with one private column per wallet. Their timers include public replay, program construction and the outer proof work. Output bytes include the public parts of the wallets. These packets still exceed the input sizes.

The 256-wallet row measures a **component** of aggregation given independently authenticated trace roots. It covers the four Reed–Solomon interpolation checks. The driver issues and replays 32,411,264 input bytes serially in both modes to preserve seeded inputs and observer order. The CSV records these separate setup costs on trial one of each run.

| Setup for the 256-wallet workload (ms) | Baseline, 1 thread | Optimized, 1 thread | Optimized, up to 12 threads |
|---|---:|---:|---:|
| Issue and replay wallets | 24,963.2 | 26,064.3 | 25,676.0 |
| Pack traces | 146.0 | 150.8 | 145.4 |
| Derive public roots | 7,900.6 | 6,526.1 | 1,623.9 |

Peak resident memory for the optimized 256-wallet benchmark process rose from 6.04 GiB at one thread to 6.42 GiB with 12 threads available.

## What changed

* The [GKR prover](../../lib/gordiehowe/folding/aggregation_gkr.h) buckets terms by the left slot. Binding either address bit preserves this ordering. Within a bucket, an index by right slot identifies equal monomials, so the prover can merge them before round one and after each challenge. This replaces a comparison sort with linear work in the number of corners and slots.
* For each [quadratic round](../../lib/gordiehowe/folding/aggregate_wiring.h), the prover accumulates the low, mixed and high products. If these sums are $A,B,C$, it sends $A$ and $(1-\eta)^2 A+\eta(1-\eta)B+\eta^2 C$. The prover reduces each accumulated dot product once. A zero suffix of the padded input table needs at most one explicit sibling per round.
* Both sides [batch the queried interpolation rows](../../lib/gordiehowe/folding/switch_domain.h). With $P$ the monic nodal polynomial, each nonsystematic entry is $P(z)/((z-x_i)P'(x_i))$. The query and input factors each apply once. Binary differences in one additive coset permute the same reciprocal table by XOR. On the odd grid, the differences reuse the encoder's convolution kernel. Systematic queries select one coordinate directly.
* The odd encoder reuses twiddle tables, skips the forward butterflies whose upper inputs are zero and consumes the permuted spectrum directly. The binary encoder streams one additive coset at a time. For a grid of size $n$ with $k$ inputs, its scratch per active row scales with $k$. The committed table still holds $16n$ elements.
* The [standalone verifier](../../lib/gordiehowe/folding/issued_signed_wallet_aggregate.h) derives its program and pin together from the received public data. It validates the shape and uses that digest for the transcript, avoiding a second hash of the freshly constructed program. The public APIs accepting a separate block and program still recompute and compare the pin. The pin and the exported program use identical batches of 64 canonical corner records.

## Reproduction

Build `aggregation_issued_bench` in Release mode on each revision. The measured macOS builds used these commands from the repository root.

```sh
cmake -S lib -B build -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_PREFIX_PATH=/opt/homebrew -DOPENSSL_ROOT_DIR=/opt/homebrew/opt/openssl@3 \
  -DCMAKE_C_COMPILER=/opt/homebrew/opt/llvm@21/bin/clang \
  -DCMAKE_CXX_COMPILER=/opt/homebrew/opt/llvm@21/bin/clang++
cmake --build build --target aggregation_issued_bench -j3
```

Run the following with a different output directory per revision and thread setting. Use `GH_THREADS=single` for both revisions and repeat with `GH_THREADS=multi` for the optimized build. The original RS driver requires single-thread mode.

```sh
export GH_ROUND_TARGET=246 GH_THREADS=single
bench=build/bench/aggregation_issued_bench
out=$(mktemp -d)
first="$PWD/analysis/fixtures/signed-v2-seed41"
second="$PWD/analysis/fixtures/signed-v2-lane1-issued"
printf '%s\n' "$first.proof" > "$out/one.txt"
printf '%s\n' "$first.proof" "$second.proof" > "$out/two.txt"
cat "$first.statement" "$second.statement" > "$out/two.statements"

"$bench" private-leaves --profile v2 --omit-terminal-coordinate --leaf-only \
  --wallet-list "$out/one.txt" --statements-in "$first.statement" \
  --rate-denominator 8 --reps 5 --proof-out "$out/leaf.bin"
"$bench" private-leaves --profile v2 --omit-terminal-coordinate --leaf-only \
  --wallet-list "$out/two.txt" --statements-in "$out/two.statements" \
  --reps 5 --proof-out "$out/pair.bin"
"$bench" private-leaves --profile v2 --omit-terminal-coordinate \
  --wallet-list "$out/one.txt" --statements-in "$first.statement" \
  --reps 3 --proof-out "$out/packet.bin"
"$bench" rs --profile v2 --lanes 256 --seed 41 --prove-endpoints \
  --terminal-cells 4096 --omit-terminal-coordinate --reps 3 --proof-out "$out/rs.bin"
shasum -a 256 "$out"/*.bin
```

The driver saves the first verified output of each run. The SHA-256 digests below also let a run on a different machine check compatibility.

| File | SHA-256 |
|---|---|
| `leaf.bin` | `316ca34410360f84f85938df3077617bddd0ba1c9d5f04006fd4b44ab6dfc726` |
| `pair.bin` | `8ba7373ff4e06f2fbaca60cac9b2f9f2cdb132b9077c2ab6a122ce699fa72755` |
| `packet.bin` | `90d8dc8cd6f1f41f16758c91aad28a8bbfc59cbcf95eabad6afe8872f9ff4cce` |
| `rs.bin` | `ab448d8bd9c00f9c3141afb1acec936b1973da34f5c52d48f12c914b643a3f79` |

## Independent verification

The [Python reader](check_signed_private_outer.py) replayed 85 challenge draws from the one-wallet leaf proof. It checked both GKR reductions, bit reconciliation, every accumulated switch target and 271 terminal interpolation equations. To repeat the check, export the public program and verify it against the existing program digest.

```sh
"$bench" private-leaves --profile v2 --leaf-only --rate-denominator 8 \
  --omit-terminal-coordinate --verify-in "$out/leaf.bin" \
  --statements-in "$first.statement" --program-out "$out/program.bin"
pin=329d6d232a6d20a88f93e5a2af0eb98ee7aab1bd7ac891b0bb614a512477520b
python3 analysis/aggregation/check_signed_private_outer.py "$out/program.bin" \
  "$pin" "$out/leaf.bin" "$first.statement" --check-algebra
```
