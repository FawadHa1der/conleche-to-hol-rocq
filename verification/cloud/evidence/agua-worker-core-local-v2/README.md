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
