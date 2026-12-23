# The folding aggregation port

This branch carries Paul Grubbs's folding aggregation, as of commit 0683c0998 of research/folding-aggregation, on the GordieHowe framework. The aggregation circuits, their wire formats and their proofs are his. The port changes how they reach the wallet verifier, how they use memory and threads, and which inputs they refuse. Every change below keeps the proof bytes of the original wherever the original measured them.

## What changed and why

**Replay through the verifier trace.** The original replays a wallet proof through its own copy of the verifier's Merkle and transcript bookkeeping. The port replays it with the ordinary verifier and asks a VerifierTrace for the records the aggregate needs. These are the opened columns' Merkle openings, the evaluation test's values, the responses H and E as SHA-256 segments, and the early GKR rounds. ProofLayout locates every part of a wallet proof and removes or restores the selected domains' path digests. The wallet layout is read from the compiled wallet system, so no offset is written into the folding code. A caller that defers a check receives it from the trace and must discharge it.

**16-byte corners.** A GKR corner holds four 32-bit words. Its coefficient is an index into the program's table of distinct coefficients. The original stored each corner in 56 bytes. With this and a buffered pin input, peak memory at 64 wallets on one thread fell from 54.4 GB to 41.1 GB.

**The pinned program.** A finished aggregate program is hashed into its pin once, on its own thread while the prover commits. Proving and verification take the program together with its pin. The original rehashed the program at every use and offered a caller-asserted way to skip the check. The port keeps the check and drops the skip.

**One pool and GH_THREADS.** The aggregate prover and verifier run on one fork-join pool of up to 32 threads under GH_THREADS=multi. Wallet replays, encodings, leaf hashes, the GKR term build and the round sums all share it. The original's separate pools and its own thread variable are gone. Chunk boundaries depend only on the sizes of the work, so a proof has the same bytes with one thread or many.

**Constant-time fixes.** The witness fills for the nonce bits, the bit counts, the private H leaves, the controls block's tape bits and the Merkle path assignment no longer branch on witness values. Neither does the odd-field encoder, which skipped all-zero rows.

**Admission estimates dropped.** The original refuses a block whose projected prover memory exceeds 256 GB. The estimate is host policy and has no part in acceptance, so the port leaves it out. The dimension checks stay.

## Byte equality with the original

Each setup below ran on the port with seed 41 and a GKR round target of 246. Its output has the same SHA-256 digest and length as the original's published row.

| Setup | Wallets | Digest | Bytes | Original's row |
|---|---|---|---|---|
| Leaf-only, rate 8, short terminal | 8 | ba401b8d | 1,527,240 | compact-switch.csv, leaf rate8 |
| Leaf-only, compact switch | 8 | 68aeba49 | 1,383,672 | compact-switch.csv, leaf compact |
| Packed wallet | 8 | 8050e316 | 975,468 | issued-packed-wallet.csv, packed-wallet 8 |
| Packed rounds | 8 | 322811e1 | 1,028,012 | issued-packed-wallet.csv, packed-rounds 8 |
| Packed H | 1 | 789242e1 | 373,332 | issued-packed-h.csv, 1 |
| Packed H | 32 | bd566a64 | 3,577,300 | issued-packed-h.csv, 32 |
| Packed opening | 1 | 24ddc86d | 114,656 | packed-openings.csv, 1 |
| Packed opening | 16 | dde1234f | 218,912 | packed-openings.csv, 16 |

The native H block at 8 wallets is 1,034,618 bytes, 192 bytes more than the original's 1,034,426. Its first 773,172 bytes are identical. The rest is one GordieHowe proof of the original's H circuit, which this framework's compiler proves in 261,446 bytes and the original's compiler proved in 261,254.

## Clean runs

Leaf-only aggregates of issued signed V2 wallets, one private H column per wallet, seed 41, GKR round target 246, one repetition each. The host was a single-socket 128-core x86-64 server with 755 GB of memory, under the schedutil governor. Each run started with the one-minute load below 8. Peak RSS is the maximum resident set size from GNU time (%M) for the whole process, including wallet issuance.

| Wallets | Threads | Prove (s) | Verify (s) | Peak RSS (GB) | Bytes | Digest |
|---|---|---|---|---|---|---|
| 64 | 1 | 197.2 | 43.7 | 41.0 | 8,889,560 | 7c817a6d |
| 64 | 32 | 28.8 | 18.3 | 42.9 | 8,889,560 | 7c817a6d |
| 128 | 1 | 405.2 | 88.3 | 81.6 | 17,046,168 | 659a49e8 |
| 128 | 32 | 56.5 | 37.1 | 83.5 | 17,046,168 | 659a49e8 |
| 256 | 1 | 838.2 | 176.9 | 162.7 | 33,230,552 | 06b2e12e |
| 256 | 32 | 117.8 | 74.5 | 164.5 | 33,230,552 | 06b2e12e |
