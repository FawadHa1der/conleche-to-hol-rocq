# Physical promotion and the parsed argument branch

All four promotion modules and the two branch modules compiled.
[The diagnostic](diagnostics.json) stopped inside the strtol request
proof of X64MainArgvReturn after the R14 fact. The original 300-second
limit held. [The independent check](check-origins.log) verified 2,041
compiles against 24,614 files. No later library gets credit from this
build. The [next build](../agua-pending-erec-suffix-v4/README.md)
isolates the R15 projection from the surrounding machine state.

[ELF inspection](comparison.json) locates the return to the comparison
test, both successors and the strtol CALL, PLT slot and versioned
symbol. [33 tests](tests.log) passed. The control proof assumes a
compatible state before the external RET and leaves actual libc behavior
open. Reconstruct the plan from [the delta](delta.json) and
[the print plan](../agua-elf-print-request-v1/plan.json).

No recursive check ran here. `full_port_complete=false`.
