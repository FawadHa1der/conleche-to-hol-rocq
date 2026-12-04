# F8 independent source-design review V1

Disposition: **source design clear for additive proof implementation, with the stated B1–B4 obligations still to prove.** This is not proof acceptance, compilation, runtime evidence, launch clearance, or F9 authorization. The frozen public theorem is an honest successful-run partial-correctness goal; no semantic callback, recursive-success law, selected intermediate endpoint, final well-formedness, or final physical frame is a premise.

Reviewed candidate: `name-promotion-actual-f8-source-design-v1.json`, SHA-256 `89e846895081e6b762ec43b8aff1533f04d110a3c979df3f4187ce4d274acb05`; document `9b49738d79073e1625952b3976472eac97a5f0ae88bee9ebe907ec89259ed8f3`; manifest `51931e3814cb7538069057736d046cedd5869876f8af47660ce1c145ba23e317`. All 53 candidate input pins were rehashed, together with the five additional narrowly selected repository source files used below. The independent packet binds before/after hashes and source excerpts. No author file was changed and no proof tool was executed.

## Public context and result

PNContext expands into exactly the eleven-clause `NPromotionWFAt`, separate number-fit/string-validity overlays, physical NameStores/string slices/pool, and separate physical and semantic promotion-memo predicates. The initial `NLive st h` is explicit. These are properties of the starting state, not assertions about a future computation. The stronger semantic memo assumption is not silently identified with upstream PMemoR.

PNCode contains 21 concrete helper lookups plus the two WordBases facts required by the existing physical number/string interner theorems. The parameter `growth` is a literal statement parameter in the nullary push lookup, not a semantic correctness callback. The nullary theorem's actual miss behavior remains responsible for showing that its growth branch is unreachable. A future loaded-program wrapper must prove these lookups; the design does not yet claim that wrapper.

PNActualPost includes the singleton encoded return and caller-local restoration, the complete existing `NPromotionPost`, final physical NameStores/string slices/pool and memo, PoolSlKeep, and equality of the raw scratchFlag words. `NPromotionPost` includes the full extension relation: old typed views, derived data, scratch tables/mode, ranks, every finite denotation observation and canonical denotation. No such property is assumed for the final state. The empty-memo corollary correctly keeps physical representation of the empty map as an initial premise. The proposed nonvacuous denotation corollary has a concrete available route through `n_promotion_rank` and `n_denote_live`; it need not settle for equality of two `None` values.

## Induction and real control behavior

The paired induction must generalize every context/state/store/rank/memo/source-word variable before induction on interpreter fuel. `AguaL.invoke` initializes callee locals from arguments and restores caller locals on return. `exec p (S k)` uses `step p (exec p k)`, and both F7 decomposition statements expose nested calls at exactly `k`. This supports ordinary simultaneous induction; a source-word induction or a same-interpreter-fuel callback is unnecessary.

The source guard rejects zero before either the persistent-input shortcut or the first memo hit. The exact F7 predecessor theorem derives `Z.to_nat(U f)=S(Z.to_nat(U(sub f(W 1))))` from the successful nonzero guard. Only outer `promote_n` decrements the source word before `pn_arm`. The string/number arms pass their unchanged source word to the child. The anonymous arm has no child and no source-zero guard; retaining a successful anonymous arm at zero remaining source fuel is correct. A string/number arm at zero would require an actual zero-source-fuel child, which the smaller interpreter-fuel outer result or existing zero-source-fuel refusal rules out.

The retained generated source confirms the real order: outer first probe, actual arm call, **new second probe**, put with that second found/slot pair, and return of the saved arm result (local 5), not the put result (local 6). The arm saves string offset/length in locals 6/7 or number in local 6 before child recursion. The F7 saved-call statements preserve these actual values and actual endpoint states. Their `hd(W 0)` expressions must be discharged using derived singleton and three-element probe results; they are not independently typed return guarantees.

The direct arm theorem is intentionally stronger than the upstream arm wrapper's scratch-only use: it accepts any live typed name. Its pure arm definition reads the view and rebuilds persistently, with no persistent-input shortcut or original-key memo insertion. For a persistent input, a real typed view and its persistent children remain available; no contradiction with the theorem's result is apparent. This stronger arm statement must still be proved rather than inferred from the upstream theorem.

## Both second-probe branches and a concrete composition clarification

The design correctly allows both found=0 fresh insertion (including actual growth) and found=1 overwrite. Acyclicity is not used to assert that the second probe misses. F4 `pn_put_actual` proves a logical bind and the write frame for either result. The original key and actual arm return are saved through the second find and put, so the unchanged F6 positive-fuel miss equation can bind the original key after the arm result.

There is an implementation detail to make explicit within B3: `pn_find_actual` supplies the physical state identity, probe return shape and logical hit/miss, but **does not expose the exact `memoFindModel` equation needed by `pn_put_actual`**. Recover that equation from the existing `memo_find_invoke` theorem using the same actual second call and `pn_find_literal`. Its conclusion is `values=memoFindModel ... /\ final=state /\ values<>[]`. The assignment `setLocs probeMiddle [2;3;4] probeValues` then leaves the heap unchanged, so the exact equation transports to the actual put caller state. Apply `pn_put_actual` there.

Do not apply `pn_find_put_actual` directly as if its `probed` state already included the caller's `[2;3;4]` assignments: that convenience theorem connects consecutive raw invokes, whereas F7 records the assignments between them. It can be used only after a separately proved invoke/local normalization. The direct `memo_find_invoke` plus `pn_put_actual` route avoids any extra public premise. This is a finite proof obligation, not a defect in the proposed public statement.

The first-hit value likewise needs the concrete checked load equation equated to `memoValue`, after probe slot normalization. F4 semantic memo soundness then supplies live persistent result and canonical meaning; no hash-table return value is presumed semantically valid from physical shape alone.

## B1: the string frame gap is genuine and has a concrete source route

The anonymous and number result records already retain the cleared interner ConstructorFrame and exact restored heap. Their memo frames compose clear, constructor and restore, using existing `name_memo_reflag_frame`, `name_memo_constructor_frame`, and transitivity.

`PersistentStringPromotion` does **not** retain the cleared `ConstructorFrame CStr` field. Its proof obtains that frame at lines 103–107 of `AguaLArenaPersistentStringPromotion.v`, uses it for physical pool preservation, and then omits it from the exported record. The proposed B1 companion is necessary; using a nonexistent projection or adding a final-frame premise would be invalid.

The frozen string result does retain enough to rederive the frame:

1. `persistent_string_preparation` gives NameStores, slices, low offset, exact StringQuery and PoolCopyFrame at `ready`.
2. `typed_name_stores_reflag`, `name_string_slices_reflag` and `string_query_reflag` give the initial cleared physical context for `nReflag st false` and `piNStrCleared ready saved`.
3. The retained bracket supplies the actual cleared `intern_nstr` invocation. `persistent_string_arguments` identifies parent and length. `string_actual_typed` needs no eleven-WF premise on the cleared typed store; the preparation's low bound discharges its cleared-flag offset condition.
4. Its conclusion supplies the missing ConstructorFrame between the actual cleared input and actual `interAfter`. If the companion also repackages typed endpoints, equality of the checked operation's result pairs identifies its newly obtained witnesses with the retained ones; do not choose new unrelated endpoints.
5. Compose the preparation PoolCopyFrame, clear frame, derived constructor frame and exact restore frame to obtain `MemoFrame namePromotionMemoSchema (heap state) (heap final)`. Then transport the initial represented memo with `name_memo_physical_frame`.

Thus the string gap is an open lemma, not evidence that the desired theorem requires an off-image eleven-WF assumption or a stronger public context. The existing records should remain frozen; an additive companion can package the old result with the new frame.

## Remaining proof obligations and boundaries

B2's arm must be transparent and definitionally the named view/children/interner fragment of the existing evaluator. The original-key bind stays in the outer positive-fuel miss unfolding. Its semantic post needs the existing F6 child success theorem, persistent checked-state/overlay lemmas, extension composition and rebuilt-name meaning; immediate parent-handle or immediate-view equality would be too strong and wrong for promotion.

For strings, transport the **original saved offset/length** query across the actual child's PoolSlKeep, using initial PoolOK, then call the persistent interner with the actual derived persistent child. Derive the view's string-validity overlay from the original view. For numbers, retain the full number-fit roundtrip from `pn_arm_number_expr_reads`; a modulo substitution for arbitrary naturals would weaken the result. B4 must combine these with B1 physical memo preservation and the distinct `name_memo_sound_checked` semantic transport.

No missing premise was found that forces weakening the public statement. This is a feasibility assessment of the source design, not a proof that the bridges or paired theorem elaborate. Implementation must close B1–B4 and the local/model equation detail above, then undergo actual fresh compilation, recursive assumption/kernel audit and source correspondence review. Actual success, totality, capacity, error restoration, other memos/caches/pins, all AM effects, whole four-store preservation and F9 remain outside this theorem's stated scope.

The historical F7 source map remains pinned to PersistentOps `805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9`. The current source is separately pinned to the proof-only repair `7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349`, under root repair record `e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a`. Future F8 full maps/plans must be new, complete, and based on the repaired source; historical maps must not be rewritten to imply old proof evidence covered it. No such successor map or acceptance is manufactured by this review.

All proof/runtime/resource/full-port acceptance flags remain false.
