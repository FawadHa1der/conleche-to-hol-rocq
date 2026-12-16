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

## Compiler diagnostic

The [driver](driver.log) exited 1 after 3,927 verified reuses, 22
new successes, seven source errors, one compiler timeout and 43
blocked modules. The [Linux wait status](verify-driver.log) matches
the terminal tool response. The [retry archive](verify.json)
compared exactly over 8,223 files. The separate archive of the 22
new objects compared to the build. The [origin review](check-origins.log)
verified 3,949 successful compiles across 50,455 files.

`AguaLPendingChildArrayScope.checked` computed false. The generated
lambda workers also write to array 145. Restoring the control word
does not restore overwritten values. The proof needs to track the
live prefix across nested calls. The other source errors involve
rewritten guard conditions, pattern variables, a name collision,
index scopes and the repeated generation load in a clear. The
300-second timeout occurred after entering `pushed_bytes` in
`X64RomParentSteps`. No timeout or failed result was promoted.
This selection has no new kernel credit. `full_port_complete=false`.
