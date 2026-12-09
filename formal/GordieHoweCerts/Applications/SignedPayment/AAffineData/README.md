# Signed V2 A affine IR

`affine-ops.bin.gz` is the deterministic `CompiledDomain::describe` affine
slice for the signed V2 payment profile. It contains 2,176 rows in three
families (`mac.A` 128, `signature.relation` 1,024,
`range.norm.z.top` 1,024). The uncompressed slice is 113,198 bytes,
SHA256 `89fcd9fc347ea04d69855b4b4f37c7cac1ae7b82f796e82bc09c6a37db94dd6e`.
It contains static compiler operations and constants, not a proof or wallet
credential.

To regenerate the byte slice in a disposable source checkout, apply
`formal/scripts/signed_v2_a_affine_trace.patch`, build the signed benchmark,
then run:

```sh
GH_DUMP_A_AFFINE=1 GH_DUMP_A_BATCH_ROW=1 GH_DUMP_A_BATCH_MAP=1 \
GH_DUMP_A_BATCH_FORM=1 GH_DUMP_SIGNED_ROOT_TARGETS=1 \
  build/bench/aggregation_signed_bench bench \
  --profile v2 --seed 41 --serial-commitments --reps 1 \
  > /private/tmp/gh-signed-a-affine.log 2>&1
python3 formal/scripts/check_signed_v2_a_affine.py \
  --native /private/tmp/gh-signed-a-affine-ops.bin \
  --log /private/tmp/gh-signed-a-affine.log
python3 formal/scripts/check_signed_v2_a_batch_terminal.py \
  /private/tmp/gh-signed-a-batch-terminal.bin
python3 formal/scripts/check_signed_v2_a_batch_map.py \
  --kernel /private/tmp/gh-signed-a-batch-kernel.bin \
  --word-at /private/tmp/gh-signed-a-batch-word-at.bin \
  --log /private/tmp/gh-signed-a-affine.log
python3 formal/scripts/check_signed_v2_root_targets.py \
  --a /private/tmp/gh-signed-a-root-targets.bin \
  --h /private/tmp/gh-signed-h-root-targets.bin
```

The checker compares the full raw export, all family sizes and compiler
operator names, the source node IDs and names in the log, and the proof SHA
`726c025abd9e43616c2cfbf8df59a06df91e8dbedc58738003e49cedebde4d4d`.
The map check validates all 8,704 Boolean identity operands and their
consecutive logical coordinates 424 through 9127. The compiled A affine
source IDs are `561 mac.carry`, `557 mac.target_bits`, `560
msg(mac.quotient)`, `36 norm.z.offset`, `562
signature.relation.shift`, and `581 range.norm.z.top`; the checker confirms
each source slot and name against the native log.
The batch row checker also recomputes every dense opening coefficient
from the original proof and checks the 139,264-byte native form when
`GH_DUMP_A_BATCH_FORM` is enabled. That form's SHA-256 is
`8448ac324f14fc393fa462f4282424b9fdb5782909ce455084643bbc660303ec`.
The root-target checker reads each native root right-hand side, recomputes
the final target from physical child measurements, and checks H's two
Frobenius targets. Its 72-byte A native export has SHA-256
`c92cba4d41a9b8a4208a2860e40964b20ca4429b30946423a1b9181de617f07e`;
the 200-byte H export has SHA-256
`f19d83983a586151e048cc27e6b0364aeb3c7fb22a433b138120508d21ffa8c6`.
The check requires these exact seed41 targets as regression fixtures while
deriving the non-target right-hand sides from the original physical proof.
