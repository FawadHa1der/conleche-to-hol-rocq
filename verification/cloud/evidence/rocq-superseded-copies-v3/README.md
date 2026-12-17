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

## Reviewed selection

The [index](index.json) binds the working copies to the checked
7,117-module build. Its [roster review](review.sh) found 11,429
redundant objects, 881,152,577 bytes, across the seven earlier
selections. All seven are outside the active build, its compiler
origins and the 45 staged-source trials. The original compiler inputs
and outputs remain in place. The verified digest is

```sh
digest=561e743301a4a37a4131ba4613c2dba8456ea7b027c17d9490dbf9db9dfdb139
```
