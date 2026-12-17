# Superseded reader and worker retries

The [manifest](../../retry-manifests/94b38f67c6bba66670a3d39bc9d53e9e7f822d95d31c23dc0979424168c152db.json)
pins worker trials 10–12 and focused reader trials 1–3. The [save](save.log)
and [readback](verified.log) covered 14,030 duplicate objects totaling
994,362,981 bytes. The local [store](store.log) holds 3,985 unique
objects. All new compiler objects, command inputs, receipts and Git
archives remain available. The [successful reader](../x64-rom-reader-v4/README.md)
and [integrated selection](../agua-worker-reader-joined-v1/README.md)
remain live origins. Restore superseded trials on this instance with

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 94b38f67c6bba66670a3d39bc9d53e9e7f822d95d31c23dc0979424168c152db \
  --index-sha256 a614336898781c144508fd260b12f489be473445e6f010324c51b606783b6c73
```

This changes only working storage. `full_port_complete=false`.
