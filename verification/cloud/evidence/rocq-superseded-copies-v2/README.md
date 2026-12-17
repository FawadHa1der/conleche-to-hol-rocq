# Older worker and reader working copies

The [index](index.json) binds 12,999 duplicate compiler objects
across six completed compile-only selections to identical sources
and object bytes in the [previous kernel run](../agua-worker-reader-audit-v1/README.md).
The copies total 1,010,001,217 bytes. New compiler outputs, command
inputs, receipts, archives, all kernel runs and the latest worker
and reader builds are excluded. The two storage batches have separate
indexes. [Tests](tests.log) cover isolation, recovery and mismatches.

Before checking a retired build directly, restore it from the live
kernel directory. Run this command for the full batch or add
`--only BUILD` for one of the six names in the index.

```sh
python3 -B verification/cloud/rocq_superseded_copies.py restore --batch copy --sha256 4ee28d546702bf7bf7c526538d1d0ead067da92d140db2032f6a82962176aae4 --apply
```

This is a working storage change only. `full_port_complete=false`.

The [dry run](dry-run.json) and [operation](retire-tool.json)
matched the same 12,999 objects. The tool verified the resulting
working directories. Free disk rose to [9,640,353,792 bytes](after.log).
