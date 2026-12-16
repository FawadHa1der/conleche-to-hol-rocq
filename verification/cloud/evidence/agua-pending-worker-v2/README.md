# From recorded subcalls to the source queue walk

[The worker proof](../../../../rocq/AguaLPendingWorker.v) combines
the recorded concrete calls with the source worker's cached state
transitions. It isolates the remaining premises at each indexed call.
They concern initialization after reset, type inference, sort checking,
the theorem branch, and the final comparison. The conditional walk
theorem does not provide those simulations or a parallel schedule.

[The compiler result](diagnostics.json) covers 3,023 modules and
35,286 imports. The three new assumption queries reported closure.
[Origin verification](check-origins.log) hashed 37,097 files.
[The archive](restore.json) matched the live build on restore.
The [last recursive audit](../agua-elf-return-trace-v2/README.md)
covers 2,062 modules. `full_port_complete=false`.
