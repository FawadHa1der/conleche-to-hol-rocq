# Preserve the level array across the worker calls

Use this [extended draft](draft.log) for the next compiler diagnostic.
It retains all ten [reader and worker roots](../agua-parent-effects-v1/README.md)
and adds `AguaLPendingChildArrayOrdered`. Expand the [delta](delta.json)
from the [shared base](../agua-output-report-v1/delta.json) as in
the [first worker diagnostic](../agua-ordered-effects-v1/README.md).

Six more modules track readability through the first slot written
in `infer_forall`, the pushes in `infer_pis` and the reads in
`infer_pis_leaf`. The proposed result supplies the array 145 premise
from the earlier plan and needs no assumption about initial array
contents. It still requires the ready visit, ordered execution,
graph and table conditions, initial sort rows and readable keys
when a successful `intern_sort` exposes a new row.

The [overlap check](overlap.py) reconstructs four source selections
from their pinned deltas. Its [report](overlap.json) identifies
3,927 common modules between this draft and the 7,032-module kernel
request. The latter includes none of the 22 new modules. All
earlier paths, source digests and direct imports match. Grouping
these worker proofs avoids repeated visits to the same generated
code, inlining and linked segments in separate checks.

The [independent source traversal](prefixes.py) reproduced the
[plans and pins](independent.log) of all three selections. The
[extended plan](../agua-parent-word-v1/README.md) adds four reader
modules. Use its compiler selection. Coqdep, compilation and
recursive checking are pending.
`full_port_complete=false`.
