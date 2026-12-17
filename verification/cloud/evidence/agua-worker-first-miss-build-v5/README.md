# Restore the full reader and worker selection

The [source comparison](comparison.json) rejoins all six x64 roots with the
80-target worker plan. It checks the five changed x64 proofs against the
[completed trace selection](../x64-reply-trace-v4/README.md) and keeps the
remaining source hashes and direct imports. Both planners agreed. All 195
joint targets are still required for the next recursive review.

The [compiler review](check-origins.log) checked 6,788 successful compiles.
All were reused. The [archive comparison](verify.json) retained a failed
AguaLPendingRuleRomCi, blocking the two other new worker modules.
The record_tail proof now passed, but write_record inferred the earlier
state from the width evidence before receiving the current call site.
The [isolated repair](../agua-rule-rom-ci-focus-v1/README.md) compiled.

The [partial check](partial.json) covers 27 commands with 2,207 closed
names, including the 406 x64 queries. The remaining three commands
require the full compiler retry. No additional recursive result.
`proof_acceptance=false`, `full_port_complete=false`.
