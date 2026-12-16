# Read and resize witnesses

The [previous run](../x64-main-read-local-v2/README.md) left two
witnesses. Pass the concrete arguments of sample_copy and weaken
the strict size bound explicitly where the copy permits exact fill.
No theorem statements changed. The [plan](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json) and retains
the same 506 modules and imports. The modeled services and memory
requirements still apply. `full_port_complete=false`.

## Compilation passed

The [retry archive](verify.json) accounts for all 506 modules. Both
witnesses compiled and the other 504 were reused. The [compiler
review](check-origins.log) verified 6,867 files. No kernel ran in
this diagnostic. Real service behavior and full correspondence
remain open. `full_port_complete=false`.
