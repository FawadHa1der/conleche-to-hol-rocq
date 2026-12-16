# Join the split worker, block and x64 builds

The [selection](delta.json) again covers nine targets, 5,982 modules
and 76,742 imports, using the [request base](../agua-elf-request-rows-v1/plan.json).
The [worker](../agua-worker-core-local-v4/README.md),
[block](../agua-worker-block-local-v1/README.md) and
[read](../x64-main-read-local-v3/README.md) builds supplied matching
successful entries for 136 of the original 146 fresh compiles.
Ten remain for this selection. The [launch](launch-tool-return.json)
uses the completed builds first, then the original compiler inputs.

Compilation is diagnostic. A recursive kernel check and the remaining
source correspondence are separate steps. `full_port_complete=false`.
