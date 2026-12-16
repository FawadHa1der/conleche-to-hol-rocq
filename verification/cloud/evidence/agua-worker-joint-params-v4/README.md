# Factor the load, spill and comparison steps

Check the reader operations at variable state before composing the
twelve concrete numeric steps. Supply the actual saved state to the
stack restore, the stored expression to the memo proof and a distinct
name to the key lookup. The 21 roots and dependencies are unchanged.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,979 verified reuses, 4 new successes,
3 direct failures and 26 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,089 files and the [origin check](check-origins.log) verified
3,983 successful compiles across 51,154 files.

All six stack modules compiled, including the common frame. The two
remaining worker errors are an accidental binder collision and an
opaque definition. The factored reader proof passed offset 163
and both reloads. It timed out applying the comparison at offset 177.
No new kernel credit is claimed. `full_port_complete=false`.
