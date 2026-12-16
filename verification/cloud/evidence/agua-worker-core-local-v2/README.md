# Worker proofs without block tables

The [smaller selection](delta.json) drops the push and table targets
of the [previous plan](../agua-worker-core-local-v1/README.md) to keep
all twelve block proofs in one [independent selection](../agua-worker-block-local-v1/README.md).
The push proof already compiled in the second joint build.
The six remaining worker targets have 3,528 dependencies including
themselves and 41,411 imports. All 3,528 entries match the
[second joint selection](../agua-ordered-workers-v2/README.md).

Of the 146 originally needed compiles, 97 occur here, 12 more with
the blocks and 28 on the x64 path. The remaining nine require
integration. The [base](../agua-elf-request-rows-v1/plan.json) is
unchanged. `full_port_complete=false`.

## First worker diagnostic

[Archive inspection](verify.json) matched 3,439 reuses, 47 new
compiles, six failures and 36 blocked dependents. The [origin
review](check-origins.log) verified all 3,486 successes against
41,689 files. The six diagnostics concern memo reset and movement,
installation choice and machine state, the zero level and pin scan.
The source order proof and installation ROM compiled. No kernel ran.
`full_port_complete=false`.
