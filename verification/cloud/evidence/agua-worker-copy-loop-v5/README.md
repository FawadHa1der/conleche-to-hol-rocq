# Derive recursive level slice reads at their call sites

Use the checked array guard, tail induction and the ls_node result
to discharge read requirements across recursive calls. Apply
the result to the [memo proof](../agua-worker-copy-loop-v4/README.md).
Initial conditions and the remaining call-site assumptions still
apply.

The [plan](retry-plan.json) rehashes all 3,859 sources and reparses
2 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,857 verified reuses, 0 new successes,
1 direct failures and 1 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 7,765 files and the [origin check](check-origins.log) verified
3,857 successful compiles across 49,132 files.

The first ls_node argument in the memo path refers to the state
after the three ilpls_find local writes. Applying read with the
original state failed even though the heap is unchanged. The
joint worker target was blocked.
No new kernel credit is claimed. `full_port_complete=false`.
