# Scratch inputs at the selected list row

The [input proof](../../../../rocq/AguaLPendingTempListPiRows.v) reduces
the width condition on each iteration of the promotion loop to a
property of the preceding successful ls_node read. It uses the
[origin](../../../../rocq/AguaLPendingTempListPiLocate.v) of the call,
[slice preservation](../../../../rocq/AguaLPendingTempListPiKeep.v)
through recursive promotion and [membership](../../../../rocq/AguaLPendingTempListPiSource.v)
in the original row.

The selected nonempty scratch slice must still be live and every
payload element direct. A typed tier observation suffices for the
second condition. Constructor tables and the independent worker
handoff and order hypotheses remain separate obligations.

The [two source plans](comparison.json) agree on 6,143 modules and
82,174 direct imports. The four drafts also pull in the existing
AguaLPendingPromoteCopy. All 79 pending sources require compilation
and recursive review. No progress is credited for the selection.

`proof_acceptance=false`, `full_port_complete=false`.
