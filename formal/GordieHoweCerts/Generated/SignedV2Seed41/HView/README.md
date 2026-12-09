# Signed V2 seed41 H view map

`params.bin.gz` is the deterministic `BitViewMap::params()` byte encoding
from the signed-payment compiler's `payment.w16.p2` bit batch. It contains
the static template DAG and per-predicate lane routing; no prover output or
credential is present. The uncompressed stream is 3,747,976 bytes with
SHA-256 `fed77d20b5d4126343cfd483d2620bfc4c6986181c95466e9cf0a12e8a5eb818`.
The committed deterministic gzip is 289,751 bytes with SHA-256
`7956b74da63191031c0c24c12a59bd7003f3b48af276daf6570e19927e4b955b`.

`seed41-inputs.bin` is the 880-byte native `word_weights` input tuple:
16 skip weights, 18 row challenges, 3 operand weights, and 16 bit-phase
equality weights. It is a regression trace, not an input trusted by the
packet-derived Lean function `SignedPaymentHViewInputs.inputs`. Its SHA-256
is `79ed81ddebc7d03f1bf4b07bd9eb8b23380d7d79a9b04beab9f48981fd20905a`.
The proof fixture SHA-256 is
`726c025abd9e43616c2cfbf8df59a06df91e8dbedc58738003e49cedebde4d4d`.

To regenerate in a temporary checkout, apply
`formal/scripts/signed_v2_h_view_trace.patch` there and rebuild the signed
benchmark. From the checkout root, run:

```sh
GH_DUMP_H_VIEW_PARAMS=1 GH_DUMP_H_WORD_WEIGHTS=1 \
  build/bench/aggregation_signed_bench bench --profile v2 --seed 41 \
  --serial-commitments --reps 1
gzip -n -9 -c /private/tmp/gh-signed-h-view-params.bin > params.bin.gz
```

The optional instrumentation patch emits `/private/tmp/gh-signed-h-view-params.bin`
and `/private/tmp/gh-signed-h-word-weights.bin`; the latter contains the
four input vectors followed by 247,593 native coefficients. Extract its
first 880 bytes to reproduce `seed41-inputs.bin`. Check the proof digest
reported by the benchmark before comparing traces.

From the repository root, check the source-derived Python replay and eight
distributed coefficients:

```sh
python3 formal/scripts/check_signed_v2_view_weights.py \
  formal/GordieHoweCerts/Generated/SignedV2Seed41/HView/params.bin.gz \
  formal/GordieHoweCerts/Generated/SignedV2Seed41/HView/seed41-inputs.bin \
  0 1 1000 10000 50000 100000 200000 247592
```

The checker reconstructs the dynamic inputs from the physical proof and
main transcript before accepting the trace. The same eight probes run in
Lean after decompressing the map:

```sh
gzip -dc formal/GordieHoweCerts/Generated/SignedV2Seed41/HView/params.bin.gz \
  > /private/tmp/gh-signed-h-view-params-run.bin
cd formal
lake build GordieHoweCerts.Applications.SignedPayment.HViewMap
lake env lean --run scripts/check_signed_v2_h_view.lean \
  /private/tmp/gh-signed-h-view-params-run.bin
```
