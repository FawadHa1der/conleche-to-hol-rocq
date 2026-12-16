# Closed live-row compiler retries

This [manifest](../../retry-manifests/11f927c023d606d29f554a9906f19612a4e12b095f6bf9fdf6b4f33e249857b5.json)
covers the first four failed retries. The successful fifth build and
the recursive boot audit stay live. All [27 tests](tests.log) passed.

The [save](save.log) covered 25,948 copies of 6,805 distinct objects.
The [local recovery store](store.log) occupies 195,271,108 bytes.
The [compaction](compact-terminal.json) and [independent check](verified.log)
retained command inputs and outputs, markers and archives. The
[before](space-before.log) and [after](space-after.log) measurements
show 1,126,027,264 additional bytes free, including intervening Git writes.

To restore these intermediate paths on this machine, while no proof
job is active, use the original builds and the recovery store.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 11f927c023d606d29f554a9906f19612a4e12b095f6bf9fdf6b4f33e249857b5 \
  --index-sha256 410ef5e3a4900151da5978e2c66e14baf61ba325189f4d3a06e7f565d00203e0
```

The [compressed index](index.json.gz) has no proof objects.
Use the original archives on another machine. Production restore
was not exercised. `full_port_complete=false`.
