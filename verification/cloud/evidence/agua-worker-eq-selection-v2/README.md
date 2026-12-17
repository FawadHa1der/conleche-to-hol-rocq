# Provisional audit union with the vector and list proofs

Both [planners](compare.py) agreed on a [119-target selection](comparison.json)
with 7,250 sources and 99,650 imports. Each earlier target and
module remains in order. The 64 additions include 40 worker and
string interner modules, seven for the return, seven for the vector
and ten worker list modules. This is a source-only checkpoint.

The [extended worker plan](../agua-worker-list-stores-v1/README.md)
adds two more modules. Reconstruct the full union after compiler
verification of the vector and worker changes. Keep the checked
7,186-module audit unchanged. No recursive check has been started
on this selection. `proof_acceptance=false`, `full_port_complete=false`.
