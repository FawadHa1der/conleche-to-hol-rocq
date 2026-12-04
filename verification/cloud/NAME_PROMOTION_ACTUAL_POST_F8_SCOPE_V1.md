# F8 actual-post composition

`AguaLArenaNamePromotionActualPost.v` adds the exact approved nine-field
PNActualPost. Its semantic field is the unchanged F6 NPromotionPost, retaining
eleven-WF, old views/derived words/ranks/denotations, scratch tables and typed mode,
numeric fit, string validity, memo soundness, and live persistent equal-meaning
result. The remaining fields retain actual values, locals, stores, slices, pool,
memo representation, PoolSlKeep and the raw scratch-flag word.

The six-field PNPhysical is an internal proof package, not a new public premise
of the intended actual-call theorem. Four structural lemmas initialize, extract
or compose its physical facts; another extracts the next PNContext from a
proved PNActualPost. Two explicit record-construction lemmas combine an already
derived pure computation and physical result using F6/B2 semantic success. Those
lemmas themselves make no actual-call correspondence claim.

The eighth proof, pn_assigned_put_physical, starts from actual find and put
invocations at the assigned second-probe state. Reviewed B3 derives that probe's
current-memory model equation, both found branches, exact put result and actual
write frame. Existing name-memo frame lemmas derive successor stores, slices,
pool, represented bound memo, PoolSlKeep and exact raw-flag preservation. It does
not use the first probe slot, presume a second miss or assume a write frame.

This module does not yet prove recursive actual promote_n or pn_arm correctness.
The capstone must derive these intermediate records inside its paired induction,
with only initial PNCode/PNContext/NLive and the actual successful call as public
premises. F9, four-store lifting, totality and full-port completion remain open.
The complete source-only map extends the frozen B4 closure by one module to876,
retains all875 previous rows/order/targets and current PersistentOps7c, and checks
the four generated labels only through retained repository snapshots.

An initial in-memory lexical check found one extra closing bracket in a nested
destruct pattern. That development diagnostic was retained before source freeze;
the corrected candidate passes the same delimiter check. No compiler or kernel
was run, and no elaboration or proof acceptance is asserted.
