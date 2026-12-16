# Isolate x64 read and allocation proofs

[This plan](delta.json) selects 506 modules and 6,788 imports for the
read chain, buffer growth witness and region chain. Each source digest
and dependency list matches the [joint retry](../agua-ordered-workers-v2/README.md).
The split permits testing the capacity and stack proofs independently
of the pending block record. All 28 modules requiring compilation
in the original forecast are disjoint from the 99 in the
[worker selection](../agua-worker-core-local-v1/README.md).
The [request plan](../agua-elf-request-rows-v1/plan.json) is the base.

The same time limits, compiler checks and eventual joint kernel
requirements apply. `full_port_complete=false`.

## First run

The [archive comparison](verify.json) confirmed 483 reuses, ten new
compiles and a timeout in X64MainReadEOF after 300 seconds. The
[origin check](check-origins.log) verified 6,611 files for all 493
successes. The region and first read chains compiled. The revised
X64MainReadMalloc compiled in 2.425 seconds after the previous timeout.
The EOF proof stopped before finishing the close stack write.
No kernel ran. `full_port_complete=false`.
