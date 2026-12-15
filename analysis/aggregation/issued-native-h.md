# Proving all binary openings of issued V2 wallets

The experimental `private-leaves --native-h` backend reduced **32,411,264 bytes of issued signed wallets to a complete 30,669,168-byte packet**. That saves **1,742,096 bytes (5.4%)** across 256 payments. The packet contains 16 native GordieHowe proofs. Each proof checks all 34 binary openings of 16 wallets. The verifier uses the packet, the ordered public payment statements and the agreed wallet profile and group width. It derives the commitment roots and all evaluation coefficients itself.

The [packed backend](issued-packed-h.md) proves the same checks for all 256 wallets in one group. It reduces the complete packet to 25,335,156 bytes with a longer proving time.

## Measured sizes

| Wallets | Shared proofs | Original bytes | Shared proof bytes | Complete packet bytes | Net bytes saved | Peak RSS (GB) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 126,828 | 102,006 | 198,858 | -72,030 | 2.44 |
| 8 | 1 | 1,013,120 | 261,254 | 1,034,426 | -21,306 | 12.00 |
| 16 | 1 | 2,028,096 | 371,000 | 1,919,180 | 108,916 | 21.39 |
| 256 | 16 | 32,411,264 | 5,936,800 | 30,669,168 | 1,742,096 | 20.51 |

All four packets verified. Separate verifier processes also accepted the saved 1-, 8- and 256-wallet packets with only the external statements and policy.

The one-wallet row uses the archived [proof](../fixtures/signed-v2-seed41.proof) and [statement](../fixtures/signed-v2-seed41.statement). The other rows use independently issued signed V2 ROM payments. Negative savings mean expansion. On the same eight inputs, the [previous compact switch](compact-switch.md) produced 1,383,672 bytes with one private column per wallet. Moving all 34 columns into the native circuit saves another 349,246 bytes (25.2%). At eight wallets the packet still exceeds the inputs by 2.1%.

At 16 wallets a single shared proof costs 371,000 bytes. Replacing the openings frees 480,000 bytes after charging for their digests. With 84 bytes of framing, the net saving is 108,916 bytes.

The smaller issued batches use the first eight and first 16 wallets of the 256-wallet run. All 256 ordered input proof digests matched the earlier [four-site interpolation benchmark](compact-switch.md#separate-interpolation-experiment). The input size and the complete packet size for 256 wallets both exclude the same 344,064 bytes of external statements. Each statement contains a 1,312-byte public key and a 32-byte payment ID. [Measurements, timings and SHA-256 file digests](issued-native-h.csv) give one run per case.

| Part of the 256-wallet packet | Bytes |
|---|---:|
| Four response arrays | 9,732,096 |
| Odd-field nonces, column values and run headers | 6,726,656 |
| Odd-field Merkle paths including counts | 2,064,000 |
| Binary Merkle paths including counts | 2,010,112 |
| Seed, phase, GKR, evaluation sumchecks and seal | 3,919,872 |
| 8,704 SHA-256 digests that replace the hidden columns | 278,528 |
| Packet header, wallet prefix lengths and proof lengths | 1,104 |
| 16 shared proofs | 5,936,800 |
| **Total** | **30,669,168** |

Removing the binary openings saves 7,958,528 bytes before charging for the digests, framing and shared proofs. The packet retains 24,452,736 bytes of the original wallets. Even reducing the shared proofs to zero bytes would leave 24,732,368 bytes in this format.

The four response arrays are the largest remaining component. They include 9,543,680 bytes of [systematic entries](../../lib/gordiehowe/folding/signed_wallet_responses.h) used for interpolation. Hiding them would also require proving their connection to the wallet transcript and openings. The 2 MB figures in the [full-circuit model](folding-and-aggregation.pdf) concern a different construction whose peak memory has yet to be established.

## What is shared

The [packet code](../../lib/gordiehowe/folding/issued_wallet_h_block.h) checks each received wallet with the native verifier. It retains the prefix through the last binary response, the binary Merkle siblings and the seal. It replaces every binary nonce, sent field value and column run control with the 34 ordered leaf digests. The verifier uses the wallet's own transcript to recover the positions of these leaves and verifies their compressed Merkle path against the original commitment.

The [new circuit](../../lib/gordiehowe/folding/signed_wallet_h_circuit.h) uses the wallet's own binary field, GF(2^128), and the native batched SHA-256 gadget. It proves the following for each column.

* The 64-byte nonce and 56 full-width words give the specified leaf hash with the native leaf tag. Each message occupies 16 padded SHA-256 blocks. A group of 16 wallets checks 544 leaves, or 8,704 compression calls.
* The two solved words, $R$ and $F^*$, satisfy the wallet's two opening equations on the same bits used by SHA-256.
* The first witness row after $R'$ lies in GF(2^16). The circuit expresses $x^{2^{16}}-x$ as a linear form in the 128 bits of that word and sets it to zero.

The native verifier runs on a placeholder containing zero binary columns and defers only the binary Merkle authentication. Wallet challenges and response extensions are independent of these omitted values. Let $s$ denote the 54 sent words in a column, $R_0,F_0$ the results of this replay, $a$ the row coefficients including the multiplier for $R'$, and $b$ the 55 batching polynomials evaluated at the query point. In characteristic two the equations are

$$
R + a \cdot s = R_0, \qquad
F^* + b \cdot (R,s) = F_0 + b_0 R_0.
$$

The verifier derives these constants from the signed wallet transcript. None are sent as extra inputs. The full-width words in the witness determine the canonical short and long runs. The inverse mapping calls the native `ColumnRuns` writer, so the packet can omit the original binary run headers. The `--check-binding` path reconstructs the original wallets byte for byte and verifies them again.

This backend uses the native GH proof system for the shared relation. Its security analysis would need to cover the new packet composition and this circuit. The Lean results for the two-field switch cover a different construction. There is no concrete security claim here for the combined protocol.

## Packet and memory policy

The header contains eight bytes (`GHWHALL` and version 1), a 32-bit wallet count and a 32-bit group width. Each wallet contributes a length-prefixed prefix, the original sibling count and siblings, the seal and 34 digests. After these records, one length-prefixed proof follows for each consecutive group. Lengths and counts are little-endian 32-bit integers. The last group repeats its final opening to fill unused circuit slots. The actual wallet count remains public.

Each proof binds the compiled system, network and ordered payments, the entire public packet prefix and the starting column index of that group. Producer and verifier select the group width from local policy. The default is the smaller of 16 and the number of wallets. One circuit is compiled and reused sequentially. Larger blocks add groups without keeping multiple prover workspaces resident.

Before constructing the batch the driver checks an empirical RAM estimate against **256,000,000,000 bytes**. For $N$ wallets and a width of $B$ wallets, it charges 8 GB of reserve, 1 MB per wallet for retained inputs, packet and replay data, and 96 MB for each of the $34B$ simultaneous columns. The column allowance covers the resident circuit, committed bits, SHA witness, proof tables and scratch space. Calibration runs of the isolated circuit peaked at 1.99 GB for 34 columns and 11.25 GB for 272. The estimate excludes transient compilation work. Actual memory use can vary with compiler, hardware and thread count.

The 256-wallet workload with width 16 projected **60.48 GB**. Its measured peak RSS was **20.51 GB** for the entire process including compilation and wallet preparation. The driver rejected a request for all 256 wallets in a single group before compiling the circuit.

## Reproduction

Measurements used the [Release build](native-performance.md#reproduction) on macOS arm64, Apple M2 Pro, 32 GiB RAM, Clang 21.1.8, with up to 12 threads. The 256-wallet packet took **27.51 s to produce and 12.68 s to verify** in one run. Production includes replay of the received proofs and building and proving the groups. Timings exclude wallet issuance and one-time compilation. Compiling the shared circuit took 122.16 s. The archive row alone enabled the extra reconstruction check during production. Wallet generation runs serially so that seeded inputs match the previous measurements.

Use the following from the repository root. The fixed seed is for repeatable test data only. Omit it when fresh proof randomness is required.

```sh
export GH_ROUND_TARGET=246 GH_THREADS=multi
bench=build/bench/aggregation_issued_bench
out=$(mktemp -d)
"$bench" private-leaves --profile v2 --native-h --lanes 256 --batch-wallets 16 \
  --seed 41 --proof-out "$out/block.bin" --statements-out "$out/block.st"
wc -c "$out/block.bin" "$out/block.st"
"$bench" private-leaves --profile v2 --native-h --batch-wallets 16 \
  --verify-in "$out/block.bin" --statements-in "$out/block.st"
```

To reproduce a single group, set both the wallet count and the group width to 8 or 16. Existing signed wallets can also be supplied by path.

```sh
wallet="$PWD/analysis/fixtures/signed-v2-seed41"
printf '%s\n' "$wallet.proof" > "$out/wallets.txt"
"$bench" private-leaves --profile v2 --native-h --seed 41 --check-binding \
  --wallet-list "$out/wallets.txt" --statements-in "$wallet.statement" --proof-out "$out/one.bin"
"$bench" private-leaves --profile v2 --native-h \
  --verify-in "$out/one.bin" --statements-in "$wallet.statement"
cmake --build build --target gordiehowe_folding_test -j2
ctest --test-dir build -R '^(SignedWalletH\.|GordieHoweIssuedBlock\.NativeH$)' --output-on-failure
```
