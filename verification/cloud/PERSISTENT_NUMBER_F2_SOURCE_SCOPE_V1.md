# F2 persistent numeric name source increment

This is source preparation only: four new modules, 449 lines and 15 proof
scripts. No compiler, coqdep, kernel or native job ran. The conservative
739-module source map retains every row, target and the full order prefix of
the frozen 696-module F1 map, including all 694 persistent-string inputs. It
adds 39 existing numeric prerequisites and four new modules. Existing queues,
sources, statements and frozen controls remain unchanged.

`AguaLArenaPersistentNumberActual` derives bounded persistent numeric cons
entries from the ORIGINAL eleven-clause `NPromotionWFAt` and explicit
`NStoreNumbersFit`. It uses concrete table-level find/push projection and
word/natural roundtrip, with no global Nat-to-word injectivity claim. Only the
persistent table's cons support is needed after the actual cleared flag
excludes the scratch branch. Both scratch and persistent tables remain in
the physical `NameStores` relation.

Its actual-call theorem applies the WF-free `number_invoke_actual` to
`nReflag st false`. A successful persistent hit yields an exact checked hit;
on a miss, the actual numeric push's full post relation gives strict capacity
through `number_after_typed_capacity`, then the fresh word and exact graph
projection give the ordinary off-image checked result. The existing
`number_actual_typed`, full-WF wrappers and full-WF projection theorems are
not applied to the off image. New local projection lemmas use only the
original invariant and concrete bounded entries. Intermediate physical
outcomes are supplied by actual execution, not by public endpoint callbacks.

`AguaLArenaNameNumberPromotionBracket` binds the exact generated
`AguaCheckerSourceFn1281` body: save CTL[1] to local2, clear it, call
`intern_nnum(parent,num)`, restore the saved word, return local3. Successful
execution derives the saved load, both store bounds, nested invocation,
predecessor interpreter fuel, caller-local restoration and final memory
equation. The saved word can be arbitrary; its nonzero Boolean interpretation
is related to the original typed mode by NameStores. There is no copy step in
this numeric bracket and no failure-path restoration guarantee.

`AguaLArenaPersistentNumberPoolFrame` derives both pool arrays, PT0, both
frontiers, PoolSlKeep and PoolOK from the actual numeric constructor frame.
It does not infer byte-for-byte scratch numeric record/slot identity from
that broad frame. Existing non-string-constructor slice preservation is
instantiated explicitly at CNum.

`AguaLArenaPersistentNumberPromotion.pi_nnum_persistent_success` assumes the
original eleven-clause invariant, numeric fit, a live persistent typed parent,
full physical NameStores, NameStringSlices, PoolOK, the exact pi_nnum/numeric
helper lookups and constructor bases, and a successful finite actual outer
invocation. It derives the nested off-image checked result and frame, converts
the result to the concrete `nPersistentInternChecked` operation, restores the
identical saved flag, and obtains all eleven clauses on the restored store.
No full or eleven-clause WF is claimed on the cleared memory with retained
scratch rows; no scratch miss or canonical W0/W1 saved flag is required.

The transparent conclusion also retains the exact output handle and caller
locals, full final NameStores, unchanged typed scratch tables and mode,
returned view/derived recurrence, old-view/derived preservation, numeric fit,
old live canonical meanings and ranks, final slices/PoolOK/PoolSlKeep, and
every original valid string query. Existing string validity is preserved as
a conditional conclusion, avoiding an unnecessary extra public input.
The full-word numeric argument has exact natural meaning `Z.to_nat(U num)`;
there is no silent truncation of an arbitrary natural payload or raw parent.
Physical slot fingerprints remain distinct from source NameHashPrimitives.

Only F2 is implemented as new source. F3 anonymous exact-store/bracket work,
F4-F9 memo/reader/recursive parent/actual entry/level composition, full AM/error
identity and synchronized four-store invariants, totality/sufficient fuel,
physical scratch reset/saved-top/generations/epochs, compiler/ABI/ISA/native
refinement and final audits remain open. All readiness, execution,
proof-acceptance and full-port-completion flags remain false.
