# Store duplicate compiler copies from the copy preparation trials

The [manifest](../../retry-manifests/b4393b3f9d497291f197db02d2175e7b99259d09c9af06208be337b6eab5b459.json)
covers nine failed diagnostic builds before the current successful
constructor and two-byte copy results. The [saved index](index.json.gz)
and [readback](verified.log) matched 22,878 redundant reused objects
totaling 1,840,978,562 bytes. The [local recovery store](store.log)
holds 3,978 distinct objects. Compiler command inputs, original outputs,
receipts and committed archives remain untouched. Restore these working
directories before using them directly as historical origins.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 b4393b3f9d497291f197db02d2175e7b99259d09c9af06208be337b6eab5b459 \
  --index-sha256 79b9aa3304f6fd5673ea08b4b5737dd496a49da584c22e28a8858ce23307dd78
```

This changes working storage only. `full_port_complete=false`.

The [launch](compact-launch.json) and [exit](compact-poll-1.json)
record successful retirement of the indexed copies after readback.
[Space after compaction](space-after.log) was 9,714,733,056 bytes.
