# Frame, local worker and comparison proof repairs

Use the seven previous targets and preserve the earlier failures.
Explicitly transport the stack bounds along the unchanged stack pointer
and give the saved-slot indices their natural-number type. Qualify the
array counter, select the exact GCD width, instantiate the loop body
and expose the memo table and lookup proof steps.

The [comparison](../agua-ordered-effects-v3/comparison.log) of the two
reader literals is unaffected. All 3,897 successful compiles from that
diagnostic are candidates for reuse.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

The driver exited 1. It verified 3,897 previous results and compiled
ten more. The GCD, level path, scratch reset and the native insertion
and return modules compiled. Two proof applications still inferred the
wrong state or command. The stack bounds now pass in the native entry,
but conversion at the next store reached the time cap. These three
failures blocked 17 modules. The 7,977-file archive compared exactly.
The [origin review](check-origins.log) verified 3,907 compiles. No
kernel acceptance.
