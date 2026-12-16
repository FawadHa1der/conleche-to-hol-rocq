# From the mapped call through a bounded output service

This [draft](delta.json) adds ten modules to the
[source report selection](../agua-source-report-v1/README.md).
Expanding against the [shared base](../agua-elf-request-rows-v1/plan.json)
reproduced 6,727 modules and 87,462 direct imports. All 6,717 earlier
entries were identical. Use the larger selection for a single compiler
pass. Neither selection is in the [active kernel check](../agua-boot-audit-v1/README.md)
as a whole.

The pin proofs track level constructor results along actual call paths.
They aim to supply the missing successor and binary children from the
prepared state. The installation fold remains explicit. Four additional
cursor writers use the same guarded-copy argument.

The output proof reads the actual format arguments from registers and
memory. Its service model appends the prefix that fits, then returns a
count or minus one. The target relates a complete appended accept line
to the checker flag, the pending computation and seven bytes of space.
A zero main status can still accompany a short write. The report refers
to that same status even if the write is short. It still needs installation,
cursor and arithmetic obligations and the worker simulation.

This is a model of a bounded service. Libc, OS writes, flushing and exit
are open, as are the modeled replies on the input path. No compiler
or kernel result is claimed here. `full_port_complete=false`.
