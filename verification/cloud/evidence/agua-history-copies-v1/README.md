# Reversible storage of historical compiler copies

The history group covers seven failed diagnostics. The existing
archive and time checks preserve the original nanosecond timestamps.

The [save](save.log) covered 13,116 duplicate compiler objects,
1,135,349,071 bytes in 2,078 distinct files. The local [store](store.log)
uses 92,023,544 bytes. All [27 tests](tests.log) passed.
The [index](index.json.gz) was compared and the recovery objects
[checked](verified.log) before the [compaction](compact-launch.json).
The [before](space-before.log) and [after](space-after.log) measurements
show 1,064,947,712 bytes more space available across the operation.

Every recorded command input, new compile, failure, source and archive
was retained. Restore the redundant copies on this instance before
using one of these failed builds as a direct compiler origin. Run
outside proof jobs from the repository root.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --batch history \
  --index-sha256 98f1254ae3ccfc00530e7d291d8af5232311fb39619dca31914d6a8895d0256b
```

The live restoration path has not been exercised on this batch.
The published archives remain the recovery source on other machines.
This is storage management only. `full_port_complete=false`.
