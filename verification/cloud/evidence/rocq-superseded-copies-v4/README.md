# Historical diagnostics, source batch

Use [the recovery procedure](../rocq-superseded-review-v1/README.md)
with `batch=source`. Preserve the worker-reader audit and all original
command inputs, compiler outputs, controls and logs.

## Reviewed selection

The [source index](index.json) has SHA-256
`ddbf830324b3784335859aaf37ca066475afa91fa8a8d0450b2595ed4b707a55`.
The live comparison identified 2,096 duplicate objects
with 86,008,852 logical bytes. The roster and hashes were checked before
retirement. Each entry is a single object basename.

| Trial | Eligible objects |
|---|---:|
| [agua-source-pending-v2](../agua-source-pending-v2/README.md) | 706 |
| [agua-source-pending-v3](../agua-source-pending-v3/README.md) | 994 |
| [x64-main-call-v1](../x64-main-call-v1/README.md) | 396 |

`proof_acceptance=false`, `full_port_complete=false`.

## Result

The [applied operation](retired.json) matched the [dry run](before.json).
All [post-operation checks](checked.json) passed with zero changes
remaining. Retain the live worker-reader audit. Restore before full
historical review, use as a direct compiler origin or re-archiving.

```sh
python3 -B verification/cloud/rocq_superseded_copies.py restore --batch source --sha256 ddbf830324b3784335859aaf37ca066475afa91fa8a8d0450b2595ed4b707a55 --apply
```
