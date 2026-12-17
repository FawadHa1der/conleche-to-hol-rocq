# First-phase return diagnostic

The [source comparison](comparison.json) selects the six x64 roots at the
end of the 80-target [worker and return plan](../agua-worker-first-miss-build-v4/README.md).
The targeted and full planners agreed on all 1,881 modules and 29,745
direct imports. The [earlier sources](initial/) preserve the nine saved
word indices that now have explicit natural number scope. Seven uses of
the allocation constant in X64ReplyDone now name X64DriverEntryBytes
explicitly to distinguish the register allocation field. The comparison
checks this exact substitution. No other statement, definition, import
or query changed. The full 6,791-module graph also matched outside
these edits.

X64ReplyFinish compiled in 4.081 seconds and X64ReplyFrame in 1.660
seconds. The fourth instruction in enter_second in X64ReplyRoute
reached the short diagnostic limit. The [archive comparison](verify.json)
and [compiler review](check-origins.log) verified 1,863 successes,
one failure and 17 blocked modules.

Use [reports.py](reports.py) with `--preview` only for this selection.
The [full roster](reports-preview.json) still needs all 30 commands
in the complete build. No new recursive result.
`proof_acceptance=false`, `full_port_complete=false`.
