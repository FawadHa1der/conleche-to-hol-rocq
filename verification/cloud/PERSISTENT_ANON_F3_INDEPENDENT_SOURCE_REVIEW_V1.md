# Independent F3 persistent-anonymous source review

Source review passed with no blocking finding in the authorized F3 scope.
All five modules, 562 source lines and 17 proposed proof scripts were read.
This is source review only: no compiler, coqdep, kernel, HOL or native tool was
run. Proof acceptance, readiness, execution authorization and
`full_port_complete` remain false. Frozen sources, statements, earlier evidence
and queues were not changed.

The candidate manifest is SHA
`0b9ac5af1a3c23aea72967f97133e108f5e5092fa94fbd46eb9f19ff987146c2`;
preparation is SHA
`395063fac5fc30cfca4dd1438cee9fe52870531dd5264d68622298e8b672d6c4`.
Root F2 authorization `82662b50...` explicitly permits F3 source companions.
All 865 inputs of that root review, all 868 candidate bound controls and 892
total bound input paths match before and after the independent check. The
independent lexical import parser and dependency traversal reproduce 751
modules and 7,447 local import edges. Every old 739/696/694 module row, source
hash, target prefix and order prefix is unchanged. The addition is precisely
seven existing anonymous prerequisites and five new modules. All archived
source and theorem-statement bytes match, and all 17 proof scripts have
Print Assumptions source commands. No such command was executed.

## Semantic and proof-source review

1. **Actual execution supplies the exact physical graph.**
   `anon_off_body_actual` decomposes the actual nullary interner body, including
   the persistent find and the scratch-open test. The find call provides both
   its logical lookup and the exact probe tuple consumed by the push. On a
   hit, `store_probe_hit_index_bounds` provides the actual index bound, the
   CAnon tag/tier formula identifies the full returned word, and
   `schema_handle_fit` justifies encode/decode; the heap is unchanged. On a
   miss, physical flag equality forces the false scratch branch. The proof
   descends into the actual `nanon_push` invocation and calls
   `anon_call_stores_persistent`, retaining precisely
   `NameStores(anonAfter graph false dd)` and the actual constructor frame.
   No existential AnonPost/AnonStoresPost graph replaces that exact graph.

   The explicit growth body remains part of the exact push declaration. Its
   existing physical proof derives nullary count zero from the probe miss and
   rules out the growth branch using layout bounds; arbitrary growth is not
   silently treated as a trusted effect. The logical derived word `dd` is
   carried in the appended graph metadata. No equality with the physical
   nullary FNV fingerprint is introduced.

2. **The anonymous miss derives zero rows from the original invariant.**
   In `promotion_anon_miss_size`, a nonempty persistent anonymous node list
   gives `nStoreView st (narrow 0 0 0) = Some NAnonymous`. That handle is
   persistent, so the reverse direction of original consP forces a lookup
   hit, contradicting the miss. This argument does not assume the cons map
   is empty just because a lookup misses; it uses the actual node view and
   original cons consistency. It needs neither a final-store hypothesis nor
   typed WF on the flag-cleared image.

   Size zero implies strict persistent capacity. Substituting zero into the
   concrete typed fresh-handle definition gives index zero, word zero and
   exact equality to `decode(makeHandle (constructorSchema CAnon) (W 0) (W 0))`. The checked operation
   therefore selects the actual persistent append, whose anonymous row count
   is one and whose total persistent count increases by one. These are
   derived facts, not public empty-table or spare-capacity guards.

3. **Typed/physical correspondence covers both branches.** Anonymous table
   find and push projection are unconditional table-level lemmas; no numeric
   representability premise is needed. A hit supplies the exact ordinary
   checked hit and unchanged full NameStores. A miss transports the actual
   lookup, uses the derived zero-size fresh handle, and identifies the exact
   physical `anonAfter` graph with `nStoreGraph(nStoreAppend ... NAnonymous)`.
   It then obtains the ordinary off-image checked result and full final stores.
   The actual-call theorem assumes original NPromotionWFAt, full off-image
   physical NameStores, exact helper lookups and a successful invocation. It
   assumes no off-image typed WF, scratch miss, output-store oracle or frame
   callback. Public composition derives the off-image physical premise from
   the original NameStores by the established reflag theorem.

4. **The literal flag bracket and fuel relationship are exact.** The expanded
   `FunDecl 0 2` constructor tokens match generated Fn1280, and its chunk maps
   `pi_nanon` to that declaration. This agrees with pinned upstream `piNAnon`:
   save CTL[1] in local 0, clear it, invoke `intern_nanon()` into local 1,
   restore local 0 and return local 1. Successful execution supplies the saved
   load, both write bounds, the actual nested call and the final memory
   equation. Generic invoke-local restoration preserves the saved local across
   the interner. Outer fuel is `S fuel`, with `exec p fuel` at the nested call.
   No assumed nested result, canonical W0/W1 flag, sufficient-fuel or
   failure-path restoration claim appears.

5. **The restored result retains all eleven clauses and exact miss facts.**
   Anonymous views have no children, so view validity and child persistence
   are discharged directly. The derived off checked result becomes the
   concrete `nPersistentInternChecked` result through
   `n_persistent_checked_from_off`. Its existing checked specification restores
   all eleven fields: children, both rank bounds, both cons equivalences,
   exact derived recurrence, both sizing clauses, both capacity clauses and
   scratch-off implication. The output also retains persistent handle/view,
   original anonymous derived value, unchanged typed scratch tables and mode,
   and old live views/derived values.

   Original NameStores relates the saved word's nonzero interpretation to
   the original typed mode. Writing back that identical arbitrary word gives
   full physical NameStores for the restored typed store. The public miss
   field identifies both the returned handle and restored store with the
   concrete persistent fresh/append result and exposes index/word zero and
   anonymous count zero-to-one. There is no hidden final endpoint premise.

6. **Pool, slices, queries, overlays and old meanings use derived frames.**
   The actual CAnon frame protects both pool arrays, PT0, both frontiers and
   array sizes. These supply PoolOK and PoolSlKeep through clear, interner and
   restore. Slice preservation explicitly instantiates the non-string theorem
   at CAnon; old valid StringQuery results follow from PoolSlKeep and initial
   PoolOK. Anonymous insertion preserves both overlays conditionally on their
   original validity, so neither numeric fit nor string validity is added as
   an unnecessary public precondition. F1 transport, using rank extracted from
   original NPromotionWFAt, gives exact old-live rank and canonical denotation
   equality. No final denotation or final WF is assumed to obtain it.

## Limits and next acceptance step

The helper lookups, including the explicit nullary growth parameter, remain
public hypotheses. Exact Fn1280 source matching is not a theorem discharging
all lookups in the whole generated program or a compiler refinement. Full
NameStores covers the three complete name cons stores; it is not the global
synchronized AM/four-store relation. The broad CAnon frame does not assert
byte-for-byte identity of scratch anonymous record/slot arrays. No parent
recursion, memo operation or actual promote_n/pn_arm entry theorem is added.

F4-F9, full error/AM identity, totality and sufficient fuel, synchronized stores,
physical reset/saved-top/generation/epoch obligations, compiler/ABI/ISA/native
correspondence and final audits remain open. The next acceptance step for this
candidate is a separately authorized actual check of the frozen source closure.
This review changes no queue and grants no execution or next-stage permission.

Evidence was obtained only from repository source/controls, explicitly named
generated `.v` source and pinned upstream source. The upstream Promote and
PromotePi files still match the pinned Git-blob identities independently
checked during F2 review. No live build, prefix, object, artifact or native
result was inspected; no proof lock or child agent was used.
