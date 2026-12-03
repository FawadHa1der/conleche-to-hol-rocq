# Fresh HOL foundation v1: independent review

The actual 17-unit Linux foundation replay passed. Its 23 serial child receipts
all record exit 0. The runtime took 39.675 seconds and sampled peak process-group
RSS was 48,115,712 bytes. The reviewed result SHA256 is
`9204921745923e465b0ed239393415bc59c7e24a45a15d62bece6b3f4d7a1dd7`.

The reconstructed source/toolchain/command chain contains 2,696 final inventory
entries. All receipt, request, log, source and object linkage was verified using
the source-reviewed verifier. A separate check confirmed 425 resource samples,
serial execution, unchanged OOM counters and resource admission/live bounds.

All 416 actual raw-log exports exactly match the pinned historical ledger in
name, order and structural conclusion. The frozen independent decoder confirmed
well-typed boolean conclusions with no free term variables; actual closedness
rows record empty hypotheses and zero free variables for every export.

The actual final state contains 3 axioms, 275 definitions and 34 rewrites. Every
state conclusion was independently decoded and its free-variable count checked.
After independently translating the earlier core serialization, the ordered
axiom/rewrite lists and old 112-definition tail match exactly across executions.
The measured addition is 163 definitions. The 14 type and 297 constant entries
preserve all old registry entries. As in the core, 32 rewrites have free term
variables; their theorem hypotheses remain empty.

This covers the fresh foundation and its exact historical export contract.
It does not establish checker5, historical registry-446 identity, stage2, native
correspondence, or full-port acceptance. `full_port_complete=false` remains
required. The independent reviewer launched no compiler or HOL process and
changed no earlier evidence.

Machine-readable evidence and the read-only audit script:

- `evidence/hol-independent-review/foundation-v1-independent-review-v1.json`
- `evidence/hol-independent-review/audit-foundation-v1-v1.py`
