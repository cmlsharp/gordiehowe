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

`bit-groups.bin.gz` records all 4,809 `TreeLayout::group_at` positions
and alias flags for the H bit stage. It confirms zero composed views, 635
aliases, and 4,174 own words. The uncompressed 76,960 bytes have SHA-256
`e4416144833380b130b9be6deb023edd2f1af956b8260411d8a541e6008597ed`;
the deterministic 8,524-byte gzip has SHA-256
`a1984517e749bc585b9d43fc91687cef0cd254c96f809939196b2c057bdc7ff8`.

`affine-ops.bin.gz` records the seven native `Flat` terms in the three H
affine families, including the complete 256-entry payment gather, 39-entry
unit gather, and six repeated origin constants. The uncompressed 9,452 bytes
have SHA-256 `bcf2ae009282f07870b791137d5fe3cecd0b8701db4ba1a405c843213078273a`;
the deterministic 970-byte gzip has SHA-256
`ed0d6f53886027984022f5d4c6a70d85fdb2d6d48745b73d65d7398f67942139`.

The H batch's first zerocheck row has 53 pad terms. The packet-derived
right-hand side is `be3d55854499eda7edaa6832ab2dae2a`; the native
1,296-byte row dump and independent source replay have the same SHA-256
`991f20149ef2d6f296c89fc7cafd01862a5f741e365a37646f8e0e64dbdacd57`.
This is a regression answer; `SignedPaymentHBatchSkip.terminalRow` derives
the row from the original packet and transcript.

The second batch row has 11 bit-phase pad terms. Its public ViewMap
constant is `0769025a3ec585afb74add6f4282c7f0`; its complete native
288-byte target and coefficient dump has SHA-256
`27b44119cc6c21e44fae45ea492bc24553f311d043568109a6c4e6930cc2c043`.
`SignedPaymentHViewPublics.constant` derives that value from the statement's
public-key bits, `SHAKE256(pk)` bits, identifier bits, and the static map.

The native signed wallet's compiler outputs can be regenerated separately.
The following command writes the public plan, program, both GKR tables and
loaders, and 106 kernel check modules. It uses the provenance markers of
the standard export check.

```sh
GH_THREADS=single build/bench/aggregation_signed_bench export --profile v2 \
  --dir /tmp/signed-v2-export --commit EXPORTER_COMMIT --run-id exports
diff -r formal/GordieHoweCerts/Generated/SignedV2Seed41 \
  /tmp/signed-v2-export/GordieHoweCerts/Generated/SignedV2Seed41
diff -r formal/Check/Kernel/GordieHoweCheck/SignedV2Seed41 \
  /tmp/signed-v2-export/Check/Kernel/GordieHoweCheck/SignedV2Seed41
```

To regenerate the ViewMap data in a temporary checkout, apply
`formal/scripts/signed_v2_h_view_trace.patch` there and rebuild the signed
benchmark. From the checkout root, run:

```sh
GH_DUMP_H_VIEW_PARAMS=1 GH_DUMP_H_WORD_WEIGHTS=1 GH_DUMP_H_BIT_GROUPS=1 \
GH_DUMP_H_AFFINE=1 GH_DUMP_H_BATCH_ROW=1 GH_DUMP_H_BATCH_PUBLICS=1 \
  build/bench/aggregation_signed_bench bench --profile v2 --seed 41 \
  --serial-commitments --reps 1
gzip -n -9 -c /private/tmp/gh-signed-h-view-params.bin > params.bin.gz
gzip -n -9 -c /private/tmp/gh-signed-h-bit-groups.bin > bit-groups.bin.gz
gzip -n -9 -c /private/tmp/gh-signed-h-affine-ops.bin > affine-ops.bin.gz
```

The optional instrumentation patch emits `/private/tmp/gh-signed-h-view-params.bin`,
`/private/tmp/gh-signed-h-bit-groups.bin`,
`/private/tmp/gh-signed-h-affine-ops.bin`,
`/private/tmp/gh-signed-h-batch-row.bin`,
`/private/tmp/gh-signed-h-batch-opening.bin`,
`/private/tmp/gh-signed-h-batch-publics.bin`, and
`/private/tmp/gh-signed-h-word-weights.bin`. The batch row is emitted by the
native verifier. The view-weight file contains the four input vectors
followed by 247,593 native coefficients. Extract its
first 880 bytes to reproduce `seed41-inputs.bin`. Check the proof digest
reported by the benchmark before comparing traces.

From the repository root, check the source-derived Python replay and eight
distributed coefficients:

```sh
python3 formal/scripts/check_signed_v2_view_weights.py \
  formal/GordieHoweCerts/Applications/SignedPayment/HViewData/params.bin.gz \
  formal/GordieHoweCerts/Applications/SignedPayment/HViewData/seed41-inputs.bin \
  0 1 1000 10000 50000 100000 200000 247592
python3 formal/scripts/check_signed_v2_h_bit_groups.py
python3 formal/scripts/check_signed_v2_h_affine.py
python3 formal/scripts/check_signed_v2_h_batch_skip.py \
  /private/tmp/gh-signed-h-batch-row.bin
python3 formal/scripts/check_signed_v2_h_view_constant.py \
  /private/tmp/gh-signed-h-batch-publics.bin
```

The checker reconstructs the dynamic inputs from the physical proof and
main transcript before accepting the trace. The same eight probes run in
Lean after decompressing the map:

```sh
gzip -dc formal/GordieHoweCerts/Applications/SignedPayment/HViewData/params.bin.gz \
  > /private/tmp/gh-signed-h-view-params-run.bin
gzip -dc formal/GordieHoweCerts/Applications/SignedPayment/HViewData/bit-groups.bin.gz \
  > /private/tmp/gh-signed-h-bit-groups-run.bin
cd formal
lake build GordieHoweCerts.Applications.SignedPayment.HViewMap
lake env lean --run scripts/check_signed_v2_h_view.lean \
  /private/tmp/gh-signed-h-view-params-run.bin
lake build GordieHoweCerts.Applications.SignedPayment.HBitStage
lake env lean --run scripts/check_signed_v2_h_bit_groups.lean \
  /private/tmp/gh-signed-h-bit-groups-run.bin
```
