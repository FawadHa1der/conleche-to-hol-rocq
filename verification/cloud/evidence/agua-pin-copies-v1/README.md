# Reversible compaction of five failed diagnostics

The [manifest](../../retry-manifests/e57281b463f0c9542b72ee6facd71b0745540f45d9c668161260f4ada1b4b1fb.json)
pins the five archived compiler retries. The [27 tests](tests.log)
passed including the fixed startup, branch and history pins.

The [save](save.log) covered 27,431 duplicate files of 6,158 distinct
objects. Command inputs, outputs and original compiler receipts remain
in place. The [recovery index](index.json.gz) was compared with the
[local store](store.log) of 179,014,385 bytes. The [two passes](compact-terminal.json)
checked the candidates and compacted them after saving. A separate
[verification](verified.log) rechecked the compacted state. Free disk
space on this instance went from [3,815,739,392](space-before.log) to
[5,079,834,624](space-after.log) bytes including intervening Git writes.

For an inspection at the original intermediate paths, with no proof
job active, use this command with the local store and original builds.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 e57281b463f0c9542b72ee6facd71b0745540f45d9c668161260f4ada1b4b1fb \
  --index-sha256 da068a2d24b3f3336f589209d9f3a4f550116c8cff287e8394901c18d708a9b3
```

The independent 6,237-module audit remains fully materialized. Use that
build directly for subsequent reuse. No production restore was run.
On another machine recover from the published compiler archives and
original provenance. The index alone contains no proof objects.
`full_port_complete=false`.
