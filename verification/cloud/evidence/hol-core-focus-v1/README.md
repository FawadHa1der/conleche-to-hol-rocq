# Cached iota selection through the core spine

The [diagnostic](diagnose_core.py) selects 24 original propositions from
rows 123 through 126. It replays 224 prerequisite proofs and checks a
701-event sequence. Independent failure handlers still require exact
statements and completed predecessors. All [seven preparation tests](tests.log)
passed. Use the [frozen extension](hol_knot_extension.py.gz) when checking
the original replay inputs.

The [first run](core-a.log) compiled the ML and passed the first two
row 123 targets. It reached the 120-second limit during the automated
search at line 66 of SOURCE_CACHED_IOTA_SELECTED_SIMULATION. The
[review](review.json) checked both receipts, the 1,712 inputs,
671 successful events and the final unfinished attempt. The
[archive](trial-core-a.tar.gz) includes the generated sources, receipts,
driver and tests. The registered prefix remains at row 110.
`full_port_complete=false`.

The [second run](core-b.log) passed the previously unfinished
SOURCE_CACHED_IOTA_SELECTED_SIMULATION. It ran for 120.277 seconds and
completed 683 events. The [combined review](review-b.json) checked
the 1,713 inputs of trial B and the two original receipts for each
run. Three targets failed. The prepared simulation and the application
join exhausted automated search depth, and ACCEPT_TAC failed in
the exact arity proof. Thirteen dependent targets were blocked. Search
in SOURCE_BETA_PEEL_TERM_FRAME hit the wall time limit. The
[trial archive](trial-core-b.tar.gz) includes the replacement and its
source generator. The earlier registry and completion flags stand.

The [third run](core-c.log) retains the selected simulation and
passes the prepared simulation, exact arity and application join.
The [review](review-c.json) verifies the new 1,716 inputs, 689 completed
events, two failures and three blocked targets. The active iota
simulation failed when introducing an existential witness, and the
spine expansion generated an unexpected number of subgoals. The
unguarded application search hit the 120-second limit before the
new beta frame proof could run. See the [trial archive](trial-core-c.tar.gz).
No change to the registered prefix or completion status.

The [fourth trial](core-d.log) ran the complete independent schedule
in 41.629 seconds. The [review](review-d.json) checked 1,716 inputs,
both receipts and the dependency order. It found 698 completed events,
including 21 of the 24 requested proofs. The old failures at 124:4 and
125:6 and the unguarded application at 126:1 now passed. The original
continuation at 125:9 hit a tactic depth limit and the beta term frame at
126:6 lacked an assumption to pop. These blocked 126:7. See the
[replay inputs and results](trial-core-d.tar.gz). This command failed.
No registration or full-port credit.

The [fifth trial](core-e.log) passed all 24 focused propositions.
The revised continuation uses the exact peel theorem and constructor
injectivity. The frame proof now closes the empty list before using
the induction hypothesis. The final application proof uses separate
lambda, stuck and reducing cases. The [review](review-e.json)
matched both receipts, 1,716 inputs, all 701 events and the final
marker. The proof run took 43.806 seconds. The [trial archive](trial-core-e.tar.gz)
contains the exact four candidates and the successful check. Full
linear replay and registration remain open.
