# A single execution from main's CALL through the two result moves

The [seven-target plan](plan.json) covers 2,008 modules and 24,089
project imports. It retains the complete [interrupted ELF selection](../agua-loaded-elf-driver-v7/README.md),
the [pending source build](../agua-source-pending-v4/README.md) and
the [caller selection](../x64-main-return-v1/README.md). The new
modules preserve the return instructions as well as the checker
text. No change was made to the 1,333 original source hashes or
import lists. The integrated audit profile checked that digest.

[main_call_status](../../../../rocq/AguaLELFVerdict.v) proposes a
common execution from the CALL, through the checker and return, to
the two register moves. The ELF contains the pin data. The entry
state still assumes the argument registers and caller memory before
the CALL. The source trace on a tagged failure can distinguish phase
A from a failure on a pending group. Its stronger decoded conclusion
requires a queue interpretation. The result in RDI and RSI is the
input of the modeled status calculation. The theorem does not execute
the remaining C code or connect each outcome to ConRon.

Use diagnostic compilation before the full recursive audit.
`full_port_complete=false`.
