# Historical diagnostics, interrupted batch

Use [the recovery procedure](../rocq-superseded-review-v1/README.md)
with `batch=interrupted`. Preserve the worker-reader audit and all original
command inputs, compiler outputs, controls and logs. The three operator
stops remain interrupted. No successful marker was inferred.

## Reviewed selection

The [interrupted index](index.json) has SHA-256
`9a2e018334974a005f832634fc0908dcd03476b43a75116ebf8786ad7463c7d2`.
The live comparison identified 5,776 duplicate objects
with 487,400,470 logical bytes. The roster and hashes were checked before
retirement. Each entry is a single object basename.

| Trial | Eligible objects |
|---|---:|
| [agua-pending-verdict-v6](../agua-pending-verdict-v6/README.md) | 1,927 |
| [agua-pending-verdict-v7](../agua-pending-verdict-v7/README.md) | 1,925 |
| [agua-pending-verdict-v8](../agua-pending-verdict-v8/README.md) | 1,924 |

`proof_acceptance=false`, `full_port_complete=false`.

## Result

The [applied operation](retired.json) matched the [dry run](before.json).
All [post-operation checks](checked.json) passed with zero changes
remaining. Retain the live worker-reader audit. Restore before full
historical review, use as a direct compiler origin or re-archiving.

```sh
python3 -B verification/cloud/rocq_superseded_copies.py restore --batch interrupted --sha256 9a2e018334974a005f832634fc0908dcd03476b43a75116ebf8786ad7463c7d2 --apply
```
