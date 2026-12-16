# Reversible storage for worker retries 1–3

The [manifest](../../retry-manifests/d80b490f2d98c0399c0acc4644e703a0b32ecaee778feac558749d245527cb76.json)
identifies three superseded failed compile-only builds. The
[fourth](../agua-worker-joint-params-v4/README.md) is still a live
origin. The [save](save.log) covers 11,489 duplicate objects,
831,196,179 bytes. There are 3,884 distinct objects in the local
[store](store.log). Each saved copy was [verified](verified.log).
Keep receipts, all direct command inputs, new objects and the original
archives. Restore on this instance before using the first three
builds as direct compiler origins.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 d80b490f2d98c0399c0acc4644e703a0b32ecaee778feac558749d245527cb76 \
  --index-sha256 4d1869d9745655465d24978abcc24f571b6613ee29280205c0edd130e7d5ccba
```

This changes only working storage. `full_port_complete=false`.
