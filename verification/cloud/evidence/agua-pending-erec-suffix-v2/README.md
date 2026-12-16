# Queue origins, suffix preservation and the x64 hint loop

[The run](driver.log) compiled 26 modules and reused 2,070 existing
Linux compiles. Independent [origin validation](check-origins.log)
checked 25,529 files for those 2,096 modules. The direct projection in
AguaLPendingOriginDriver passes within the original limits. The tail
ABI, installation suffix, EREC loss reduction and conditional loop of
180 hint requests now compile. The suffix still needs the actual
handle bounds and preservation through later writes.

X64MainPrologue failed at the initial Retained frame. Four dependents
were blocked. [The diagnostic](diagnostics.json) follows direct
dependencies back to that single failure. Reproduce it with
`python3 -B review.py /workspace/.proof-native/agua-pending-erec-suffix-v2`.
The two archives preserve the build without objects and just the
new objects. The [plan delta](delta.json) uses
[the print request](../agua-elf-print-request-v1/plan.json) as its base.

This compile-only run did not extend the [2,062-module recursive
audit](../agua-elf-return-trace-v2/README.md). `full_port_complete=false`.
