# Join the worker parameter and memo invariants

Use the [20 roots](selection.log) for the next diagnostic.
[Five new modules](draft.log) join the two [earlier reductions](../agua-joint-span-v1/README.md).
The source planner reconstructed the [seven nested plans and pin lists](independent.log)
in [one traversal](prefixes.py). The CLI round trip and [seven tests](plan-tests.log)
also passed. Expand the [delta](delta.json) from the shared base as
for the [first effects request](../agua-ordered-effects-v1/README.md).

The proposed `AguaLPendingParamJoint.both` uses the occupied environment
records to supply the parameter vector read by `slp_go` and threads the
memo table and parameter rows from `infer` to `whnf`. It still requires a
ready visit, ordered execution, an observed graph, valid initial tables,
sorts, decoded headers, parameter rows and a valid initial memo table.
It also requires `AguaLPendingParamOrigins.Raw` at both worker roots.
This last condition concerns tag-four reads in temporary array 192.
The range and alignment of the referenced triples remain to be proved.

This compiler plan has 4,000 modules and 51,630 imports. All 3,927
earlier modules match the previous compiler origin. The 73 additional
sources are outside the 94-target audit. Compilation and recursive
checking remain pending. `full_port_complete=false`.
