# Input bytes, installation and the loaded checker

The [source plan](plan.json) includes 5,172 modules and 65,377 imports.
All entries of both the [frontend plan](../agua-prepared-source-rows-v1/README.md)
and the [record plan](../agua-pending-pool-v1/README.md) match, including
their full import lists. The new target is
[AguaLELFInstallation](../../../../rocq/AguaLELFInstallation.v).
Two other targets retain the concrete append and value installation
proofs for later composition. This plan has yet to run.

The proposed statement uses one execution starting at the mapped checker
address. It keeps the resource branch, the direct rejection word, the
non-fuel error and the final memory relation. Any successful handoff has
a preparation witness for the same bytes, declaration rows, heap and
pending count. The malformed-input clause permits a resource exit,
a direct rejection or a phase A error.

The queue statement isolates one missing implication. For a successful
pending traversal the group pointers must still be shown to decode.
Given that fact the statement recovers a unique queue with the exact
calls. It does not identify that queue with the declaration-level fold,
prove the high-level meaning of each call, or show sufficient fuel.
The loaded program here uses the fixed bias, memory layout and explicit
space condition in the [ELF plan](../agua-loaded-elf-driver-v4/README.md).
Installation correspondence, the full error relation, runtime identity
and recursive checking remain open.

`full_port_complete=false`.
