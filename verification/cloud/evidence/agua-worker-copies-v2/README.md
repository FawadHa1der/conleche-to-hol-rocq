# Superseded worker retries 4–9

The [manifest](../../retry-manifests/58da41778b4a87c7b67eac5f09a739714e6222ecde61105fb0c142d442847500.json)
pins six failed compiler trials. The [save](save.log) covers 23,458
reused objects totaling 1,730,281,999 bytes. Its local [store](store.log)
holds 3,966 unique objects. Every saved copy passed a [readback](verified.log)
before compaction. The current [v10](../agua-worker-joint-params-v10/README.md)
origin is untouched. All receipts, direct command inputs, newly compiled
objects and Git archives remain in place.

Restore these duplicate working copies on this instance before using
these older trials as compiler origins.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 58da41778b4a87c7b67eac5f09a739714e6222ecde61105fb0c142d442847500 \
  --index-sha256 b05c257192c0387854a1c2cb6d1abbb8261348066f1c20dfde703dba286ea522
```

This changes only working storage. `full_port_complete=false`.
