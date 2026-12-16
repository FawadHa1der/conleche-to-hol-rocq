# Reversible storage of ordered worker compiler copies

This [manifest](../../retry-manifests/69405f48ab04d03b9d17a2bf59dc4d1a5df1cd89eda2c566c4a17afc7055b95e.json)
covers the first four failed ordered-effects runs. The fifth
and later compiler origins were left intact.

The [save](save.log) covered 14,668 duplicate compiler objects,
987,115,442 bytes in 3,814 distinct files. The local [store](store.log)
uses 143,931,607 bytes. All [27 tests](tests.log) passed.
The [index](index.json.gz) was compared and the recovery objects
[checked](verified.log) before the [compaction](compact-launch.json).
The [before](space-before.log) and [after](space-after.log) measurements
show 864,112,640 bytes more space available across the operation.

Every recorded command input, new compile, failure, source and archive
was retained. Restore the redundant copies on this instance before
using one of these failed builds as a direct compiler origin. Run
outside proof jobs from the repository root.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 69405f48ab04d03b9d17a2bf59dc4d1a5df1cd89eda2c566c4a17afc7055b95e \
  --index-sha256 bda45c46ddc48b26ada4686493eed6f60902b56fbbeb4dc6872b0b28a7ecca68
```

The live restoration path has not been exercised on this batch.
The published archives remain the recovery source on other machines.
This is storage management only. `full_port_complete=false`.
