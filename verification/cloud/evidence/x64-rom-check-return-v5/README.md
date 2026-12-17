# Compile the five-write argument preservation proof in context

Use the [exact focused source](../x64-rom-check-outer-argument-focus-v1/README.md). Keep the
[original plan](../x64-rom-check-return-v1/README.md), all proof targets and
both new assumption reports. The driver must check the changed proof
and every remaining dependent.

The [plan](retry-plan.json) rehashes all 1,787 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,779 verified reuses, 1 new successes,
1 direct failures and 6 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,623 files and the [origin check](check-origins.log) verified
1,780 successful compiles across 24,347 files.

The full build checked the caller proof. In the fold continuation
a local equality named RAX shadowed the hardware register. Six modules
were blocked, including both query files.

No new kernel credit is claimed. `full_port_complete=false`.
