One M2 Pro CPU thread, GH_GPU off against on; medians of nine proofs after a warm-up
(three runs for the aggregates). benchmarks/gpu_compare.py; commit ce27e4ec plus the working tree.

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
