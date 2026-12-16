# Iota proof replay for rows 120 through 122

The [selection](static.log) includes all 24 proof targets with 150
shared prerequisite proofs, 567 events and 1,645 pinned inputs before
writing the generated sources. The [six tests](iota-tests.log) cover
the selection, visibility, dependencies and changed candidates. Each
branch checks its own exact conclusion. A failure blocks downstream
uses and forces the diagnostic to fail. No missing proof is supplied
as an axiom. See the [driver](diagnose_iota.py) and
[candidate generator](make_iota.py). These files run in
`/workspace/.proof-native/hol-120-next` alongside the restored
`hol-beyond-110` tree with `verification/cloud` on the Python path.

This replay gives no extension or registration credit. The full port
remains incomplete.

The [first diagnostic](iota-a.log) completed 481 prerequisite events
before `SOURCE_CONSTANT_SCOPED` failed in `Source_value_scope`. None
of the 24 targets ran. The [review](review.json) verifies both receipts,
1,674 execution inputs and the exact event prefix. The
[archive](trial-iota-a.tar.gz) retains generated sources, the driver,
the candidate, the logs and receipts for this attempt.

The [second trial](iota-b.log) restores `const_value` from the pinned
source before the failed initializer. Its [archive](trial-iota-b.tar.gz)
includes the revised driver and tests. The first five row 120 proofs
passed. The binder simulation reached its search depth limit, blocking
three proofs. Row 121 continued until `SOURCE_BULK_PI_RESIDUAL_CHAINED`
hit the 120-second timeout. The review checks 545 completed events and
the failed, blocked and unfinished events. This is a failed diagnostic.

The [third trial](iota-c.log) resolved the search timeout in
`SOURCE_BULK_PI_RESIDUAL_CHAINED` by splitting the expression and
rewriting. Of the 24 exports, 13 passed, four failed and seven were
blocked. The [review](review.json) checks all 557 successful events,
the failures and their downstream blockers. Its
[archive](trial-iota-c.tar.gz) retains the same driver as B and the
separate C candidate and generator. Registration is unchanged.

The [fourth trial](iota-d.log) passed 21 of 24 exports, including all
nine of row 120. Only the final index simulation at row 121 failed
(`DISCH_TAC`), blocking the typed and final simulations at row 122.
The [archive](trial-iota-d.tar.gz) includes the three candidates and
the pinned lexer spacing from the extension. [Review](review.json)
matched 565 successes, one failure and two blocked events in this run.

The [fifth trial](iota-e.log) passed 22 of 24 exports. All row 121
targets now passed. The typed simulation in row 122 reached a proof
search depth limit and blocked the last export. The
[archive](trial-iota-e.tar.gz) preserves the new index proof, its
generator and the complete run. No HOL registration follows.

The [sixth trial](iota-f.log) passed 23 exports, then reached the
120-second limit in the last simulation. Its [archive](trial-iota-f.tar.gz)
preserves the typed proof and the remaining search.

**The [seventh trial](iota-g.log) passed all 24 exports.** Explicit
witnesses in the final simulation replace the search. The
[review](review.json) verifies all 568 events and the final
`B113_END`, compares 1,675 execution inputs and checks both receipts.
The [archive](trial-iota-g.tar.gz) retains the candidate, generated
modules and evidence from this 30.716-second replay. The seven trials
together accounted for 1,931 distinct files in the review. The
registered prefix still ends at row 110.

The [extension snapshot](hol_knot_extension.py.gz) contains the exact
Python input from `59efcbea0`. The review checks the uncompressed
bytes against the original receipt. After staging later proofs, the
review reproduced the saved JSON report byte for byte.

The [clean tactics](../../hol_iota_tactics.py) remove diagnostic printing.
The [regression test](../../test_hol_knot_extension.py) compares
them against all three candidates from the seventh trial, including
the generated proof checks. All 26 extension tests passed. The clean
extension still needs the full replay and independent review.
