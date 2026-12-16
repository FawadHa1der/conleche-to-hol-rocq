# Reversible storage after the successful worker build

The [second manifest](../../retry-manifests/7dcd3d45cbc26cf9e31faebc5a3ea4f972b6d180015552c8c6023f87afb1bf87.json)
covers ordered-effects attempts five through seven. The successful
eighth attempt remains a live compiler origin.

The [save](save.log) covered 11,363 duplicate compiler objects,
796,541,247 bytes in 3,870 distinct files. The local [store](store.log)
uses 157,477,791 bytes. All [27 tests](tests.log) passed.
The [index](index.json.gz) was compared and the recovery objects
[checked](verified.log) before the [compaction](compact-launch.json).
The [before](space-before.log) and [after](space-after.log) measurements
show 653,312,000 bytes more space available across the operation.

Every recorded command input, new compile, failure, source and archive
was retained. Restore the redundant copies on this instance before
using one of these failed builds as a direct compiler origin. Run
outside proof jobs from the repository root.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 7dcd3d45cbc26cf9e31faebc5a3ea4f972b6d180015552c8c6023f87afb1bf87 \
  --index-sha256 890ce448510a7ceb01bcf4bdf11038c365ce469ec271bfb4ef0008ccb4cae9a0
```

The live restoration path has not been exercised on this batch.
The published archives remain the recovery source on other machines.
This is storage management only. `full_port_complete=false`.
