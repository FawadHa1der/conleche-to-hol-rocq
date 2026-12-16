# Correct the output request's direct dependencies

The [revised selection](delta.json) imports X64PrintGuard directly
for the two skipped choices in the sequential run. Compared with the
[initial request](../agua-elf-print-request-v1/README.md) only
AguaLELFPrintRequest changed. This leaves 2,050 modules and 24,878
direct imports. All 2,013 records from the pending verdict check are
identical. The [literal comparison](literals.log), [PLT extraction](plt.json)
and [21 mutation and source tests](static-tests.log) passed again.

From the repository root, reconstruct both files in a fresh directory.

```sh
cd verification/cloud
python3 -B rocq_plan_delta.py unpack evidence/agua-elf-print-request-v1/plan.json evidence/agua-elf-print-request-v2/inputs evidence/agua-elf-print-request-v2/delta.json
```

The caller still takes a prepared machine state, explicit file slices
and relocated addresses. Compilation, recursive checking, startup,
loader correctness, actual library effects, exit and the parallel
execution remain open. `full_port_complete=false`.
