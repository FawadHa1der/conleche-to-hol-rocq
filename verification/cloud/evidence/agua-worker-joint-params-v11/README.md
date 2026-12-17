# Reader branch continuations

Check tag fall-through and the two-way character jump on abstract
states, then instantiate them at their exact ROM addresses.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 4,004 verified reuses, 0 new successes,
2 direct failures and 6 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,072 files and the [origin check](check-origins.log) verified
4,004 successful compiles across 51,752 files.

The tag branch now checks. The full spill_steps proof closed in
0.005 s. The next timeout was at the first saved_slot application.
Both loop_jump and char_tail passed before the other timeout at
the tail application of one_char.
No new kernel credit is claimed. `full_port_complete=false`.
