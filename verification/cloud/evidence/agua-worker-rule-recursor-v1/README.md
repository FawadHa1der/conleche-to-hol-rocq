# Follow the physical recursor through promotion

The [draft](../../../../rocq/AguaLPendingRuleRecursor.v) starts at an
allocated record with vector origins or a preserved earlier record.
It follows the actual tag test and successful promotion call to derive
the new table bounds and entry histories. The empty case permits an
arbitrary table pointer. Each live record still needs a trace from the
initial producer. Native vector origins, preservation through unrelated
writes, the other worker invariants and the reachable runtime link
remain obligations.

[Compare the source plans](compare.py) with the verified
[history selection](../agua-worker-rule-histories-v1/README.md).
The [comparison](comparison.json) retains every earlier target and all
6,346 earlier module records. One module adds 36 theorems in two
namespaces, all listed in a single qualified assumption command.
The first validation took 1.41 seconds to extend the plan and 8.26
seconds for independent full traversal, with identical pins and order.

Source checks only. Compilation and recursive checking remain pending.
`proof_acceptance=false`, `full_port_complete=false`.
