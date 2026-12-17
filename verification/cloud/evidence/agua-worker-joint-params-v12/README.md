# Reader register and flag transport

Lift stack facts through register and flag changes before applying the
scan and saved-slot lemmas. Keep the inner updates abstract during these
applications.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 4,004 verified reuses, 1 new successes,
1 direct failures and 6 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,074 files and the [origin check](check-origins.log) verified
4,005 successful compiles across 51,767 files.

The full X64RomScanSteps module compiled. In X64RomWordSteps
saved_slot passed. The next timeout came at the second image
preservation argument in read_word. Six modules remain blocked.
No new kernel credit is claimed. `full_port_complete=false`.
