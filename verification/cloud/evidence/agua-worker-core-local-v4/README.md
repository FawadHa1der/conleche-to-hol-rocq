# Specialize the queue and record lemmas

The [previous diagnostic](../agua-worker-core-local-v3/README.md) left
three source errors. Supply the entry list to the queue lemma, the
actual empty locals at the record call and the explicit search
continuation to the pin proof. The [selection](delta.json) changes
only those three proof bodies with the same [base](../agua-elf-request-rows-v1/plan.json),
six targets and 3,528 modules. `full_port_complete=false`.

## Successful diagnostic

All 3,528 modules compiled. The [archive comparison](verify.json)
verified eight new compiles, 3,520 reuses and no failed or blocked
module. [Origin checking](check-origins.log) accounted for all 42,662
files. This build supplies the worker inputs for the combined retry.
No recursive check ran here. `full_port_complete=false`.
