# Independent F2 persistent-number source review

Source review passed with no blocking finding in the authorized F2 scope.
This is a review of source statements, proof scripts and dependency bytes.
No compiler, coqdep, kernel, HOL or native check was run; proof acceptance,
readiness, execution authorization and `full_port_complete` remain false.
The frozen candidate and earlier queues were not changed.

The reviewed candidate is `PERSISTENT_NUMBER_F2_SOURCE_SCOPE_V1.md`, the four
new Rocq modules, and candidate manifest
`495b851be581aadf66ed74d55d802c52b4c79744269df9ee47ea4c6f381d2d48`.
The independent checker bound 859 files, checked their hashes before and
after, and independently reconstructed 739 modules and 7,282 local import
edges. All 801 inputs of root F1 review `927b8a73...` and all 806 candidate
bound controls remain unchanged. Every old 696/694 module row, source hash,
target prefix and order prefix is preserved. The extension is exactly 39
existing numeric prerequisites and four new modules: 449 lines, 15 closed
proof scripts, exact archived statement matches and 15 Print Assumptions
commands. These are source counts, not proof acceptance counts.

## Semantic review

1. **The actual bracket is exact.** The expanded `FunDecl 2 4` constructor
   sequence matches generated `AguaCheckerSourceFn1281`, and the same source
   chunk maps `pi_nnum` to that declaration. Its source counterpart in pinned
   `Promote.lean` saves CTL[1] in local 2, writes zero, calls
   `intern_nnum(parent,num)` into local 3, restores local 2 and returns local 3.
   The source proof uses successful interpreter execution to obtain both
   write bounds and the actual nested invocation. Generic `invoke_locals`
   supplies the saved-local equation across the nested call. Outer fuel is
   exactly `S fuel`; the nested call uses `exec p fuel`. This is a conditional
   success theorem, with no termination, sufficient-fuel or failure-restoration
   claim. The helper lookups remain explicit premises; no full generated
   program lookup or compiler correspondence is claimed.

2. **The cleared image is handled without typed WF.**
   `promotion_number_actual_off` calls the existing WF-free
   `number_invoke_actual` with full physical `NameStores` at
   `nStoreGraph(nReflag st false)`. Its only typed WF is the original
   `NPromotionWFAt hashes st rank`. It does not call the full-WF wrappers or
   full-WF numeric projection theorem on the cleared image. This matters
   when the original live scratch rows remain present while the flag is zero.
   The physical reflag theorem retains all anonymous, string and number cons
   stores in both tiers; it does not assert the eleven-clause scratch-off
   implication during this intermediate state.

3. **Numeric projection uses bounded support correctly.** Original consP and
   `NStoreNumbersFit st` derive `NumberEntriesFit` for the persistent cons
   entries. For a duplicate or shadowed entry, membership yields *some*
   lookup value for its key; the proof does not identify that value with the
   shadowed entry's value. ConsP supplies a live node with that same numeric
   payload, and node representability supplies the key bound. Table-level
   find and push projection therefore use bounded equality, without global
   natural-to-word injectivity. The input `num` has exact meaning
   `Z.to_nat(U num)`; `word_number_fits` and `word_number_encode` cover every
   word, including the largest one. Physical slot fingerprints and source
   derived hashes remain separate.

4. **Both actual persistent outcomes construct the checked operation.** A
   persistent hit transports the actual table lookup and uses the actual
   index bound to obtain the encode/decode roundtrip. No spare capacity is
   required for a hit. The scratch outcome is excluded by the actual false
   graph flag, without a scratch-miss assumption. A persistent push supplies
   the full physical `NameStores(numberAfter ...)` postcondition through
   actual execution. Its appended count proves strict pre-append capacity;
   `number_selected_fresh_word` then identifies the returned handle. The new
   table-level graph projection yields precisely the ordinary off-image
   `nStoreInternChecked` successor. The public theorem assumes neither this
   endpoint nor a final-store/frame callback. The lower outcome-to-projection
   lemma has an intermediate physical outcome premise, which the actual-call
   theorem discharges from execution.

5. **Restoration recovers the original eleven clauses.** A live persistent
   typed parent supplies the number view's child validity and persistence.
   `n_persistent_checked_from_off` converts the derived off-image checked
   result into the concrete `nPersistentInternChecked` result. The existing
   checked specification then supplies all eleven original fields: child
   liveness/rank/persistence, persistent and scratch rank bounds, both cons
   equivalences, exact derived recurrence, both sizing invariants, both
   capacity invariants, and the scratch-off implication. The conclusion
   retains the new persistent handle's exact view and derived value,
   unchanged typed scratch tables and mode, and every old live view and
   derived value. `NameStores` relates the saved word's nonzero interpretation
   to the original typed mode. Restoring that *identical word* recovers the
   final physical relation; no W0/W1-only saved-flag guard is introduced.

6. **Pool, slices, queries and F1 overlays have concrete support.** The actual
   CNum constructor frame protects both pool arrays, PT0, both frontiers and
   all array sizes. These equations establish PoolOK and PoolSlKeep through
   clear, interner and restore. Existing non-string-constructor preservation
   is instantiated at CNum for `NameStringSlices`, and original valid string
   queries follow from PoolSlKeep and the original PoolOK. F1 checked
   lemmas preserve numeric fit using the word-derived number bound and
   preserve string validity conditionally on its original validity. Old live
   ranks and canonical denotations use the previously reviewed F1 transport
   with rank extracted from the original eleven clauses. No final denotation
   or final WF is supplied as an input to obtain these conclusions.

## Scope retained

This is a typed live-persistent-parent numeric bracket result. Its public
premises state that restriction explicitly. It neither recursively promotes
the parent nor supplies a raw-parent-word corollary. Full `NameStores` means
the three complete physical name cons stores; it is not the upstream global
`ArenaD` or a synchronized four-store invariant. The broad numeric constructor
frame does not establish byte-for-byte identity of scratch numeric record
and slot arrays, and the report does not claim that identity.

F3 anonymous composition; F4-F9 memo, readers, parent recursion, actual entry
and level composition; full AM/error identity; synchronized stores; totality
and sufficient fuel; physical reset, saved tops, generations and epochs;
compiler/ABI/ISA/native correspondence; and final audits remain open. This
review authorizes no new source stage or execution and replaces no queue.
The next acceptance step for F2 is a separately authorized actual proof check
of the frozen source closure. The existing scheduling and proof-slot owner
remain authoritative.

The machine-readable review and the independent evidence manifest accompany
this report. The checker read only repository controls and source, explicitly
named generated `.v` source and pinned upstream source. Pinned Promote and
PromotePi Git blob hashes were independently compared with the checkout. One
initial checker run stopped before writing evidence because a reviewer-owned
excerpt range exceeded a source file's line count; correcting that range
produced the recorded passing run. No candidate byte changed.
