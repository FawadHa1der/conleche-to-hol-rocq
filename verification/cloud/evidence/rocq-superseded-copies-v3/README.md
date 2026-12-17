# Planning recovery of superseded diagnostic objects

The [third batch](../../rocq_superseded_copies.py) selects seven
earlier compile-only builds. Five have full archives, two use compact
retries. A candidate must have the same source and exact object bytes
as in the [7,117-library kernel build](../agua-worker-reader-audit-v1/README.md).
Keep all command inputs and outputs in place. Exclude the active
compiler origins and the parents of the two older recovery indexes.
For full archives the index also binds the original nanosecond times.
[46 fixture tests](tests.log) passed, including partial recovery,
changed files and separate batch selection.

When proof directories are idle, generate the index in a fresh file
using `python3 -B verification/cloud/rocq_superseded_copies.py plan --batch trace`.
Review and commit index.json before using its digest for a dry run.
No storage changes have been made by these tests.

`proof_acceptance=false`, `full_port_complete=false`.
