# Source rows and the installed handle bounds

[This diagnostic](delta.json) selects AguaLPendingPrepared and its
2,722 modules with 31,089 imports. Unpack against the [row
plan](../agua-elf-request-rows-v1/plan.json). Of those modules, 2,007
are identical to the [2,117-module build](../agua-pending-erec-suffix-v9/README.md).

Compared with [the first draft](../agua-pending-source-match-v1/README.md),
the ordered witness keeps the actual closed scratch flag. For a row
that enqueues, the physical reads of the name, type, parameters and
value use persistent handles. The proof uses the actual tag and
the same prepared declaration index to derive Fits and immediate
readback. To decode this same group at a later pending call it still
needs preservation over the remaining suffix. The full frontend
witness and recursive checks remain separate obligations.

This is a compiler diagnostic plan. `full_port_complete=false`.
