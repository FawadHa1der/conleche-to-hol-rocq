# Branch test fixed, register conversion timed out

[Compilation](driver.log) used the same nine targets as [v1](../agua-elf-main-return-v1/README.md).
X64OutputPaths compiled in 2.74 seconds. Its assumptions query printed
one closure under the global context. [Rechecking](check-origins.log)
authenticated 432 successful compiles, including 431 copies. The
earlier run still supplies the unvisited independent modules.

The [resource stop](diagnostics.json) happened in X64OutputReason
while changing the whole value of the machine state in copy_step
after writeReg32_zero_extends. The runner stopped the command after
300.10 seconds. Peak sampled group RSS was 936,062,976 bytes.
The stopped command has no successful object. Run review.py with
the extracted build directory at its recorded path to repeat
the receipt, input, trace and order checks. The [delta](delta.json)
uses the same base plan as v1. build.tar.gz also contains the
exact plan, pins, sources and log.

The [next diagnostic selection](../agua-elf-output-local-v1/delta.json)
uses five roots with 461 modules and 5,916 direct imports, including
32 of the 47 extensions, before returning to the larger linked targets.
Only X64OutputReason and X64OutputTable changed. Keep words opaque
in conversion, prove the low-32-bit identity once, and supply the table
offset explicitly. The kernel audit and return proof are still open.

`full_port_complete=false`.
