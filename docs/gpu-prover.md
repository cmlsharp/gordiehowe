# GPU proving for GordieHowe

The device backend moves three kinds of work to a GPU and leaves the proofs' bytes unchanged: hashing a table's columns and building their Merkle tree, Reed–Solomon extension of Goldilocks rows, and (measured, not dispatched) sumcheck rounds over Goldilocks². On an M2 Pro it hashes 3.7 to 11 times as fast as one CPU core and extends Goldilocks rows 5 to 19 times as fast. End to end, on one thread, that is **2.0× to 2.4× on a large Goldilocks statement, about 1.1× on the issued-wallet aggregates and on the post-quantum mDL's Goldilocks arm, 1.03× to 1.07× on SHA-256 statements, and nothing measurable on the signed payment and the other small proofs**. Commitments are a quarter of the ordinary prover, and the rest of both provers is mostly binary-field arithmetic, where the GPU loses to a single CPU core. On the thread pool the CPU's eight performance cores hash as fast as the device, so there only large Goldilocks row extensions are dispatched.

The aggregate's larger gain is not from the GPU. Its outer prover was single-threaded; on the CPU's eight performance cores it now proves **3.7 to 4.2 times faster (two wallets: 3.52 s to 0.87 s; eight: 14.5 s to 3.4 s)** with the same bytes, and on those threads the device adds nothing. [The outer prover on CPU threads](#the-outer-prover-on-cpu-threads) has the measurements.

The reason is hardware. An Apple-silicon CPU core has instructions for carry-less multiplication (PMULL) and SHA-2; the GPU has neither and wins only by width. That is enough for SHA-256 and for 64-bit modular arithmetic. It is not enough for GF(2¹²⁸) and GF(2²⁵⁶), whose products the device computes at 0.60 and 0.74 of **one** core's rate. Everything below follows from those three numbers.

The backend is opt-in at build time (`-DGORDIEHOWE_MLX=ON`) and at run time (`GH_GPU=on`). Without both, the provers are the CPU provers. The plan this document replaces is in the history of this file (commit `1ce38e67`); the last section says what of it was not adopted and why.

## What runs where

| Work | Device kernel | Against one M2 Pro core | Dispatched under `GH_GPU=on` |
| --- | --- | --- | --- |
| Column hashing and Merkle levels, SHA-256 | `commit_columns`, `commit_messages` | 3.7× at 8 MB, 9× at 64 MB, 11× at 512 MiB | Past 4 MB of table on one thread; never on the pool |
| The same, SHA-384 | same | 2.9× at 8 MB, 5.6× at 512 MiB | same |
| Goldilocks Reed–Solomon row extension (F_p², F_p⁴ by coordinate) | `extend_rows` | 4.9× at 32 rows × 4,095; 17× to 19× from 128 rows × 65,535 | Past 2¹⁹ residues on one thread, 2²¹ on the pool |
| Binary-field (LCH14) cosets, GF(2¹²⁸) and GF(2²⁵⁶) | `binary_coset_fft` | 0.5× to 0.6× | Never on Metal (`GH_GPU=force` only); by default on CUDA |
| Product-sumcheck rounds, Goldilocks² | `Gl2Sumcheck` | Break-even at 2¹⁸ elements; 3.6× at 2²⁰, 6× at 2²² | No prover: every layer of the present systems is below break-even |
| Outer GKR, switch rounds and query weights, GF(2²⁵⁶) | none | (binary-field products: 0.74×) | CPU |
| Zerocheck batches, GKR and openings of the ordinary prover | none | | CPU |

Sizes and ratios are from [the kernel record](../analysis/gpu/kernels-m2pro.txt), medians of five runs after a warm-up against one CPU thread. The crossovers are in [`crossover`](../lib/gpu/gpu_backend_mlx.cc) and can be overridden with `GH_GPU_MIN_BYTES`, `GH_GPU_MIN_RESIDUES` and `GH_GPU_MIN_LEAVES`.

## Measurements

All on a Mac mini with an M2 Pro (8 performance and 4 efficiency cores, 19 GPU cores, 32 GB), macOS 15.7, Clang 21.1.8 Release, MLX 0.32.5. A Spotlight indexer and, for the application runs, another job were using two to three cores throughout; they load both sides of every comparison. Times exclude one-time compilation of the statement and the device's start (kernel load and self-test: tens of milliseconds once the system has cached the compiled shaders, about 12 s the first time a kernel source is seen on a machine).

### Field products: why binary fields stay on the CPU

| Field | One core, products/s | Device, products/s | Ratio |
| --- | --- | --- | --- |
| Goldilocks | 8.4 × 10⁸ | 0.9 × 10¹⁰ to 1.4 × 10¹⁰ | 11× to 17× |
| GF(2¹²⁸) | 1.0 × 10⁹ (PMULL) | 6.0 × 10⁸ | 0.60× |
| GF(2²⁵⁶) | 2.5 × 10⁸ (PMULL) | 1.8 × 10⁸ | 0.74× |

The device product is sixteen 32 × 32 integer products per limb pair, with three zero bits between an operand's bits so that no carry crosses a gap, then the schoolbook product of limbs and a fold by the field's low polynomial (`0x87`, `0x425`). A Karatsuba kernel over 16-bit limbs would do fewer integer products; we estimate at most twice the present rate, which would still leave the whole device below two CPU cores. This estimate is not measured. The M2 Pro has eight performance cores, so for binary-field work the next step on this machine is CPU threads, not the GPU. A CUDA device has far more integer throughput and may reverse this; that is why the binary-field kernels exist and are tested.

One structured case was measured. Every product of a sumcheck fold has the round's challenge r as an operand, and x ↦ r·x is GF(2)-linear, so 32 byte-indexed tables built on the host turn a GF(2²⁵⁶) product into 32 lookups and XORs. That kernel runs at 6.0 × 10⁸ products/s: 3.2 times the general kernel and 2.4 times one core, still a third of what eight cores do with PMULL. It is not in the backend. [Measurement script](../analysis/gpu/fixed_operand_mul.py)

### The two reference workloads

| Workload | CPU, one thread | Device on, one thread | Speedup | Bytes |
| --- | --- | --- | --- | --- |
| Signed SHA-256 payment, V2 ROM (prove) | 73.5 ms | 76.9 ms | none measurable | 126,828, identical |
| of which commitments | 18.3 ms | 15.1 ms | 1.21× | |
| Two archived wallets, one hidden column each (prove) | 3.77 s | 3.45 s | 1.09× | 768,028, identical |

The payment's only dispatched kernel is the binary domain's 8 MB commitment (7.7 ms on the CPU, 4.0 ms on the device, in the profiler's `bin.ligero.merkle`). The 3 ms it saves is inside the run-to-run spread of a 75 ms proof on this machine, which is why the first row shows no gain. Its odd-field rows (2¹⁸ residues) are below the extension's crossover: inside the prover the device took between 2 and 7.5 ms for them from process to process, against 4 ms on the CPU.

Where the aggregate's time goes, single-threaded, from the profiler scopes this branch adds to the outer prover (`--diagnostics profile`):

| Phase | CPU | Device on |
| --- | --- | --- |
| Outer GKR over GF(2²⁵⁶) (`outer.bin.gkr`) | 1,202 ms | 1,199 ms |
| Encoding the 16-row tables (`outer.bin.encode`) | 781 ms | 771 ms |
| Query weights (`outer.bin.weights`) | 388 ms | 391 ms |
| Leaf hashing and trees (`outer.bin.leaves`, `.tree`) | 402 ms | 70 to 76 ms (`outer.bin.device`) |
| Wallet replay and public reconstruction (`agg.replay`, `agg.read_part`) | 461 ms | 454 ms |
| Everything in the odd field | 2 ms | 2 ms |

The first three rows are GF(2²⁵⁶) products and are 77% of the outer proof. The device's share is the fourth row.

### Applications

| Statement | Prove, CPU | Prove, device | Speedup | Commit, CPU | Commit, device | Peak memory, device |
| --- | --- | --- | --- | --- | --- | --- |
| Signed SHA-256 payment (ML-DSA-44 emulated), `v2` | 73.5 ms | 76.9 ms | 0.96× | 18.3 ms | 15.1 ms | 1.0 GiB |
| Signed SHA-256 payment, `v2q` | 174.1 ms | 168.0 ms | 1.04× | 34.8 ms | 31.2 ms | 1.1 GiB |
| 2¹⁷ Goldilocks² products (zerocheck), `v2` | 210.2 ms | 107.3 ms | 1.96× | 160.4 ms | 58.4 ms | 0.6 GiB |
| 2¹⁷ Goldilocks⁴ products (zerocheck), `v2q` | 541.7 ms | 230.7 ms | 2.35× | 417.7 ms | 105.1 ms | 0.9 GiB |
| ML-DSA-44 emulated, `v2` | 31.6 ms | 31.8 ms | 1.00× | 8.2 ms | 8.2 ms | 0.4 GiB |
| ML-DSA-44 emulated, `v2q` | 78.0 ms | 74.4 ms | 1.05× | 16.6 ms | 15.9 ms | 0.5 GiB |
| Falcon-512 emulated, `v2` | 23.3 ms | 22.4 ms | 1.04× | 6.7 ms | 6.4 ms | 0.3 GiB |
| Falcon-512 emulated, `v2q` | 49.8 ms | 50.7 ms | 0.98× | 13.8 ms | 14.0 ms | 0.4 GiB |
| ML-DSA-44 native, `v2` | 39.0 ms | 38.5 ms | 1.01× | 8.4 ms | 8.3 ms | 0.2 GiB |
| ML-DSA-44 native, `v2q` | 96.9 ms | 97.1 ms | 1.00× | 19.2 ms | 19.0 ms | 0.3 GiB |
| Falcon-512 native, `v2` | 55.4 ms | 54.1 ms | 1.02× | 9.3 ms | 9.0 ms | 0.2 GiB |
| Falcon-512 native, `v2q` | 250.4 ms | 250.7 ms | 1.00× | 20.0 ms | 19.7 ms | 0.4 GiB |
| ECDSA mDL, `v2` | 49.5 ms | 49.8 ms | 0.99× | 15.4 ms | 15.6 ms | 0.8 GiB |
| ECDSA mDL, `narrow` | 65.0 ms | 65.0 ms | 1.00× | 23.7 ms | 23.6 ms | 0.4 GiB |
| Falcon-512 ring of 1,024, `v2` | 21.0 ms | 20.9 ms | 1.00× | 14.3 ms | 14.4 ms | 0.3 GiB |
| ML-DSA-44 ring of 1,024, `v2` | 128.0 ms | 128.0 ms | 1.00× | 80.1 ms | 80.1 ms | 0.4 GiB |
| Falcon-512 ring of 1,024, `v2q` | 48.2 ms | 45.5 ms | 1.06× | 34.2 ms | 32.3 ms | 0.3 GiB |
| Post-quantum mDL, F_q arm, `v2` | 263.8 ms | 266.9 ms | 0.99× | 46.7 ms | 41.8 ms | 2.2 GiB |
| Post-quantum mDL, Goldilocks arm, `v2` | 237.5 ms | 207.7 ms | 1.14× | 56.0 ms | 29.4 ms | 2.2 GiB |
| Post-quantum mDL, F_q arm, `v2q` | 602.2 ms | 601.6 ms | 1.00× | 76.8 ms | 66.9 ms | 3.0 GiB |
| Post-quantum mDL, Goldilocks arm, `v2q` | 531.1 ms | 488.5 ms | 1.09× | 89.6 ms | 47.4 ms | 2.9 GiB |
| SHA-256 of 32 KiB, `narrow` | 130.0 ms | 124.5 ms | 1.04× | 32.8 ms | 22.8 ms | 1.7 GiB |
| SHA-256 of 256 KiB, `narrow` | 1.04 s | 1.00 s | 1.03× | 234.8 ms | 167.9 ms | 12.1 GiB |
| SHA-256 of 32 KiB, `wide` | 292.4 ms | 272.5 ms | 1.07× | 68.0 ms | 51.5 ms | 2.3 GiB |
| Issued aggregate, 1 wallet | 1.89 s | 1.70 s | 1.11× |  |  | 1.7 GiB |
| Issued aggregate, 2 archived wallets | 3.77 s | 3.45 s | 1.09× |  |  | 2.9 GiB |
| Issued aggregate, 4 wallets | 7.68 s | 6.98 s | 1.10× |  |  | 5.1 GiB |
| Issued aggregate, 8 wallets | 15.90 s | 14.47 s | 1.10× |  |  | 8.5 GiB |

One CPU thread, `GH_GPU=off` against `on`. Prove is the prover's whole time (witness generation, commitment, proving); medians of nine proofs after a warm-up proof, each variant a fresh process (three runs for the aggregates). [Per-run data](../analysis/gpu/m2pro-runs.csv) · [Driver](../benchmarks/gpu_compare.py)

What the rows show:

- **Goldilocks-heavy statements gain.** The 2¹⁷-product zerocheck's commitment falls from 160 to 58 ms (`v2`) and from 418 to 105 ms (`v2q`), and the proof with it. The post-quantum mDL's Goldilocks arm gains 1.09× to 1.14× the same way. This is the device's row extension at 12× to 19× one core.
- **Binary-field and native-field statements gain only their hashing.** SHA-256 of 256 KiB, the largest binary statement here at one second, commits in 168 ms instead of 235 ms and proves 3% faster: the other 800 ms is its binary-field zerocheck and openings, which stay on the CPU. The native lattice proofs, the ECDSA mDL and the rings do not reach a crossover and are unchanged.
- **Rows within a few percent of 1.00× are noise.** Another job and the indexer held about three cores during these runs; repeated runs of the same variant moved by ±4%.
- **The aggregates gain about 1.1× at every size** from 1 to 8 wallets: the share of hashing in the outer prover does not change with the block.

Multi-threaded, the same machine load made run-to-run spread larger than most differences ([recorded runs](../analysis/gpu/m2pro-multi-runs.csv), fifteen proofs per variant), so no multi-threaded speedup is claimed. The one robust observation is the reason for the pool's policy (see Threads below). The 2¹⁷-product statement at `v2q`, whose row extension is dispatched on the pool, went from 260 to 200 ms in that record and from 204 to 181 ms in an earlier one.

### The outer prover on CPU threads

With `GH_THREADS=multi` the outer prover and verifier start a pool on the performance cores and run their kernels in chunks ([`aggregate_parallel.h`](../lib/gordiehowe/folding/aggregate_parallel.h)). Proofs are the same bytes in both modes: every chunked kernel combines exact field sums. "Before" is this branch at `5175c4a0`.

| Wallets | Prove, before | Prove, 1 thread | Prove, 8 threads | Speedup | Verify, before | Verify, 8 threads | Peak memory, before → 8 threads |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 1.73 s | 1.59 s | 0.46 s | 3.7× | 0.57 s | 0.29 s | 1.7 → 2.1 GiB |
| 2 (archived) | 3.52 s | 3.19 s | 0.87 s | 4.0× | 1.14 s | 0.57 s | 2.8 → 3.4 GiB |
| 4 | 7.32 s | 6.56 s | 1.74 s | 4.2× | 2.37 s | 1.16 s | 4.9 → 5.2 GiB |
| 8 | 14.46 s | 13.36 s | 3.41 s | 4.2× | 4.71 s | 2.36 s | 8.1 → 8.7 GiB |

Medians of three runs per cell; device off. With the device on, one thread proves in 1.43, 2.86, 5.90 and 11.97 s (the 1.1× above), and eight threads in the same time as without it, since nothing is dispatched from the pool. [Per-run data](../analysis/gpu/outer-threads-m2pro.csv)

What changed, in the order of what it saved on the two-wallet block:

1. **The kernels run in chunks.** Encoding (each row's first block, then each later coset, as separate tasks, then an interleave of the row-major scratch into the column-major table), leaf hashing, the GKR's term products, round sums and table folds, the query-weight rows, the switch rounds. Outer proof and commitments: 2.76 s to 0.61 s.
2. **The pin was hashed twice.** The block's pin is a SHA-256 of the whole public program, about 400 MB and 200 ms for two wallets. The circuit's constructor set it and `AggregateProgram::valid` then recomputed it to compare it with itself, in the prover and in the verifier. Removing the second hash is most of the single-threaded column's gain, and the verifier's 1.14 s to 0.90 s on one thread.
3. **The remaining pin overlaps the commitments.** The witness's assignment and its two initial commitments need the program but not the pin, so a worker hashes the pin while the other threads commit.
4. **The term sort uses an integer key.** The wiring terms were sorted by a comparator of bit widths; they are now keyed by their interleaved address, split into buckets in chunks, and the buckets sorted on the pool. The GKR's setup, mostly this sort, went from 0.41 s to 0.09 s.

The pool has eight threads, not twelve: its idle workers spin, and a kernel ends when its slowest chunk does, so a thread on an efficiency core costs more than it adds (two wallets: 0.86 s on 8 threads, 0.94 s on 12, 1.19 s on 4). `GH_AGGREGATE_THREADS` overrides the count.

On x86-64 Linux (an EPYC 9754 shared with other jobs, so indicative only) the two-wallet block is the same file and proves in 7.03 s on one thread and 2.37 s on eight cores of one L3 group (`taskset -c 120-127`). Unpinned it took 4.59 s: the pool keeps a kernel's chunks on the L3 of the thread that opened them (`gordiehowe/threads.h`), so threads scattered over many L3 groups mostly idle.

Where the two-wallet block's 0.86 s goes on eight threads: commitments 240 ms (encode 176, leaves 50, tree 9), with the pin hashed alongside; GKR 249 ms (setup 91, round sums 78, term folds 26); query weights 73 ms; and 230 ms that is still serial, namely the public program's construction (135 ms) and two native replays per wallet (96 ms). The serial part is why the speedup is 4× and not 8×.

### Sumcheck rounds

A device round (fold both tables at the challenge, sum the next round's pairs, return four residues to the host) takes 0.25 to 0.4 ms whatever the size up to 2¹⁶ elements: that is the cost of completing a device graph. A CPU core does a round of 2¹⁶ Goldilocks² elements in 0.43 ms. A whole product sumcheck therefore breaks even at 2¹⁸ elements and reaches 3.6× at 2²⁰ and 6× at 2²² when the tables return to the CPU at 2¹⁴ elements for the short rounds. The signed payment's whole odd-field GKR sumcheck takes 8.3 ms on one core, a few dozen device completions' worth of time for hundreds of rounds, so its rounds are cheaper on the CPU than a device completion, and no prover dispatches to these kernels. They become useful for statements whose layers reach 2²⁰ field elements in a Goldilocks field.

## Design

**One interface, no device types.** [`gpu_backend.h`](../lib/gpu/gpu_backend.h) names tables by pointers and strides and returns digests and field elements in host memory. The provers' headers include it in every build; a build without MLX links a stub whose mode is always off. The call sites are [`LigeroProver::commit_compute` and `interpolate_rows`](../lib/ligero/ligero_prover.h), [`BasicMerkleCommitment::commit_table`](../lib/merkle/merkle_commitment.h), [`SwitchCommitment`](../lib/gordiehowe/folding/recursive_switch.h) and [`SwitchDomain::encode`](../lib/gordiehowe/folding/switch_domain.h). Each keeps its CPU routine as the other branch of one `if`.

**The host keeps the protocol.** Every transcript write, challenge, random draw, nonce and proof encoding stays on the host in its existing order. The device sees a table and returns the Merkle heap in the layout of `BasicMerkleTree` (so openings are the unchanged CPU code) or the extended rows. Salts are drawn from the prover's engine in the same order as on the CPU before the device is called.

**Exact representations.** A field whose elements are their canonical encodings in memory (GF(2¹²⁸), GF(2²⁵⁶), Goldilocks and its two extensions, confirmed at run time by [`memory_is_encoding`](../lib/gpu/field_encoding.h)) is hashed in place: the leaf kernel reads the row-major tableau region or the column-major outer table with strides and builds the SHA stream `0x01 || salt || column`. Any other field is serialized by the host and hashed by `commit_messages`. Goldilocks kernels read and write canonical residues, with exact 128-bit products from 32-bit partial products folded by 2⁶⁴ ≡ 2³² − 1. The kernels use integers only, so their outputs are exact, and equal to the CPU's because both compute the same field elements.

**One kernel source, three compilers.** [`kernel_source.h`](../lib/gpu/kernel_source.h) holds every kernel in a small C dialect that is valid Metal Shading Language, CUDA C++ and host C++ after a three-line prelude. [`pipelines.h`](../lib/gpu/pipelines.h) composes kernels into the entry points over an executor: the MLX executor builds a lazy device graph, and a host executor runs each kernel's C++ rendering once per device thread. [`kernel_host_test`](../lib/gpu/kernel_host_test.cc) runs the device's differential checks over the host executor in every build, on x86-64 Linux included, with the grid rounded up to whole blocks of 256 as a CUDA launch rounds it. A kernel bug is therefore caught without a device.

**Failure.** A device error (a kernel that does not compile, a refused allocation, any MLX exception) turns the backend off for the rest of the process and throws `DeviceError`. `BasicPrepared::prove` and `BasicIssuedSignedWalletAggregate::prove` catch it, discard the unfinished proof and prove again on the CPU with fresh randomness: a faulty device may already have returned a wrong digest or codeword, and an opened column of a wrong codeword is not masked. `GH_GPU_FAIL_AFTER=n` injects a failure at the n-th device call for the tests. The device also runs a self-test against OpenSSL before its first use and stays off if it fails.

**Memory.** Row batches are split so that no kernel writes more than 128 MiB. Without the split, a 256-row extension to 2¹⁸ columns, whose stage arrays are 800 MB each, took 3.6 s instead of 0.21 s. A contiguous table of 16 MiB or more (the outer prover's) is mapped where it lies, which MLX does for page-aligned host memory; smaller tables and row-major regions are copied into device memory. The two measurements disagree and the prover's decides: in a warm loop the copy is faster (48 ms against 58 ms for a 512 MiB commitment, since MLX reuses its buffer), but in the aggregate prover, where the device buffer would be new, mapping takes the first commitment from 113 to 141 ms down to 70 to 76 ms. `GH_GPU_WRAP=0` or `1` forces either.

**Threads.** One mutex serializes the device, since the two domains of a multi-threaded proof commit from different pool threads. On the pool, hashing is never dispatched: over three alternations of 30 proofs of the 32 KiB SHA-256 statement, the commitment took a median of 14 to 21 ms with the device off, the same with the device started but unused, and 27 ms with its hashing dispatched from a pool thread. Row extension is dispatched there from 2²¹ residues.

## Build, run, test

```sh
python3.13 -m venv ~/.cache/gordiehowe/mlx-venv
~/.cache/gordiehowe/mlx-venv/bin/python -m pip install mlx
cmake -S lib -B build-mlx -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_CXX_COMPILER=/opt/homebrew/opt/llvm@21/bin/clang++ \
  -DCMAKE_C_COMPILER=/opt/homebrew/opt/llvm@21/bin/clang \
  -DCMAKE_PREFIX_PATH=/opt/homebrew -DOPENSSL_ROOT_DIR=/opt/homebrew/opt/openssl@3 \
  -DGORDIEHOWE_MLX=ON -DGORDIEHOWE_MLX_PYTHON=$HOME/.cache/gordiehowe/mlx-venv/bin/python
cmake --build build-mlx --target aggregation_signed_bench -j 6
GH_GPU=on GH_THREADS=single build-mlx/bench/aggregation_signed_bench bench --profile v2 --seed 41 --reps 5
```

MLX compiles the kernels at run time, so the Command Line Tools suffice and no offline Metal compiler is needed. The MLX package's CMake targets name framework paths inside Xcode.app; [`lib/gpu/CMakeLists.txt`](../lib/gpu/CMakeLists.txt) links `libmlx.dylib` by path instead.

`GH_GPU` is `off` (the default), `on` (a kernel where a call is past its crossover) or `force` (a kernel for every supported call, including the binary-field ones that lose: the setting of the tests).

| Check | Command |
| --- | --- |
| Kernels against OpenSSL, `BasicMerkleTree`, the field classes and the encoders, on the device | `build-mlx/gpu/gpu_backend_test` |
| The same checks over the kernels' host rendering, any build | `build/gpu/kernel_host_test` |
| Device provers produce the CPU's bytes: payment at V2 ROM and QROM, aggregate, injected failures, pool threads | `ctest --test-dir build-mlx -R GordieHoweDevice` |
| Kernel throughput record | `build-mlx/bench/gpu_kernel_bench --reps 5` |
| Application comparison | `python3 benchmarks/gpu_compare.py --build build-mlx --out DIR` |

## CUDA

The same kernels compile as CUDA C++ through MLX's `cuda_kernel` when the backend is built against a CUDA build of MLX (`-DGORDIEHOWE_MLX=ON -DGORDIEHOWE_MLX_CUDA=ON`, the default off Apple platforms). **This path has not run on a CUDA device.** What is established and what is not:

- The CUDA text of every kernel differs from the host rendering only in its prelude (`__device__`, the thread index from `cooperative_groups::this_grid().thread_rank()`). The host rendering passes every differential check on arm64 macOS and x86-64 Linux, including the guard `if (thread >= lim[0]) return;` that a CUDA launch needs: MLX launches `ceil(grid / block)` whole blocks ([MLX source, `custom_kernel.cpp`](https://github.com/ml-explore/mlx/blob/main/mlx/backend/cuda/custom_kernel.cpp)), so threads past the grid exist.
- Not established: that NVRTC accepts the text (it is plain C with `unsigned long long` arithmetic; MLX passes no language-standard flag), that the helper typedefs `u32` and `u64` do not collide with MLX's device headers, that `mx::allocator::malloc` memory is host-writable before evaluation on that backend as it is on Metal, and every performance number. `gpu_kernel_emit cuda` prints the exact text handed to NVRTC, for inspection.
- The first thing to run on a CUDA machine is `gpu_backend_test`, then `ctest -R GordieHoweDevice`, then `gpu_kernel_bench`. `binary_arithmetic_pays()` returns true on CUDA on the expectation above; set it from the `GPU_MUL` lines.

## What the plan proposed and this does not do

- **A device-owned table and tree handle with indexed reads until the last opening.** The heap and the extended rows come back to host memory instead, so openings are the existing CPU code. On unified memory the copies are 1 to 15 ms at the sizes measured, and a handle would have had to thread through both provers' opening paths.
- **Sumcheck on the device** for `SingleHand::prove`, the batched zerocheck and the outer GKR. Measured above: the odd-field layers are below the device's break-even, and the binary-field ones multiply slower on the device than on one core.
- **The outer odd-field encoder** (cyclic convolution over Goldilocks). It is 0.45 ms of the two-wallet aggregate.
- **Interpolation-weight accumulation and switch-round folds** of the outer prover: GF(2²⁵⁶) products.
- **Batched throughput across proofs.** The mutex makes concurrent provers share the device correctly; no coalescing of several proofs' tables into one dispatch was built.

## Next steps

1. The outer prover's serial quarter: the wallets' native replays are independent of one another and could run one per thread, once `prepare` and the replay are checked for shared scratch; the public program is built wallet by wallet into shared vectors and would need per-wallet pieces to build in parallel.
2. Run the CUDA path on a device and set the binary-field policy from its `GPU_MUL` ratios.
3. Revisit sumcheck dispatch when a statement has Goldilocks layers of 2²⁰ elements.
