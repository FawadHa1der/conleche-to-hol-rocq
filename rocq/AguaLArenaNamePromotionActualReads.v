(** F8-B3 source candidate: exact actual reads and assigned second probe.
    The find model equality is recovered from memo_find_invoke, then moved
    across the actual setLocs heap identity before pn_put_actual. No first
    probe slot, guessed find model, second-miss assumption or consecutive
    invoke shortcut is used. This is a local bridge, not recursive F8. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaLevelColumnCode AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameRank AguaLArenaNameStores AguaLArenaTypedNamePromotionReaders
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionControl
 AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical
 AguaLArenaNamePromotionMemoCalls AguaLArenaNamePromotionMemoFrames AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaLevelColumnCode AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameRank AguaLArenaNameStores AguaLArenaTypedNamePromotionReaders
 AguaLArenaNamePromotionReaderExpr AguaLArenaNamePromotionControl
 AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
 AguaLArenaNamePromotionMemoCodec AguaLArenaNamePromotionMemoPhysical
 AguaLArenaNamePromotionMemoCalls AguaLArenaNamePromotionMemoFrames.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionActualReads.
Local Opaque U W ld64 readWord.

Lemma pn_heap_set_locs s destinations values : heap(setLocs s destinations values)=heap s.
Proof.
 revert s values;induction destinations as[|destination rest IH];intros s values;[reflexivity|].
 cbn[setLocs];rewrite IH;reflexivity.
Qed.

Lemma pn_arm_ready_fields s tag tier index :
 let ready:=setLoc(setLoc(setLoc s 2 tag)3 tier)4 index in
 heap ready=heap s /\ locals ready 0=locals s 0 /\ locals ready 1=locals s 1 /\
 locals ready 3=tier /\ locals ready 4=index.
Proof. cbn zeta;cbn[setLoc heap locals Nat.eqb];repeat split;reflexivity. Qed.

Theorem pn_memo_value_expr_read s value : evalE pnMemoValueExpr s=Ok value ->
 value=memoValue namePromotionMemoSchema(heap s)(locals s 3).
Proof.
 intro Read;cbn[pnMemoValueExpr evalE bind]in Read.
 unfold memoValue,namePromotionMemoSchema;cbn[memoArray].
 symmetry;eapply pn_arm_checked_read;exact Read.
Qed.

Theorem pn_tier_test_persistent st m h :
 NameStores(nStoreGraph st)m -> NLive st h ->
 eqb(handleTierWord(encode h))(W 0)=persistent h.
Proof.
 intros Stores[node View].
 destruct(name_arm_typed_read st m h node Stores View)
 as[Fit[Wide[Bound[ScratchOn[Tag[Tier[Index Row]]]]]]].
 rewrite Tier;unfold persistent.
 pose proof(handle_tier_bound NameKind h)as TierBound.
 destruct(Z.eqb(tier h)0)eqn:Zero.
 - apply Z.eqb_eq in Zero;rewrite Zero;apply X64Words.eqb_refl.
 - apply X64Words.eqb_false;intro Same;apply(f_equal U)in Same.
   rewrite !U_W in Same;rewrite !Z.mod_small in Same by(unfold wordModulus;lia).
   apply Z.eqb_neq in Zero;contradiction.
Qed.

Theorem pn_find_assignment_model p fuel state (key:handle NameKind) probeValues probeMiddle destinations :
 lookup p "pn_find"=Some AguaCheckerSourceFn1310 ->
 invoke p(exec p fuel)"pn_find"[encode key;W 0]state=Ok(probeValues,probeMiddle) ->
 probeMiddle=state /\
 heap(setLocs probeMiddle destinations probeValues)=heap state /\
 memoFindModel namePromotionMemoSchema(heap(setLocs probeMiddle destinations probeValues))
  (encode key)(W 0)=probeValues /\ probeValues<>[].
Proof.
 intros Lookup Run;rewrite <-pn_find_literal in Lookup.
 destruct(memo_find_invoke p "pn_find" namePromotionMemoSchema fuel state(encode key)(W 0)
  probeValues probeMiddle Lookup Run)as[Model[Middle Nonempty]].
 split;[exact Middle|split].
 - rewrite pn_heap_set_locs,Middle;reflexivity.
 - split;[rewrite pn_heap_set_locs,Middle;exact(eq_sym Model)|exact Nonempty].
Qed.

Theorem pn_put_after_assigned_probe p findFuel putFuel state (key result:handle NameKind) probeValues probeMiddle
 values final memo :
 lookup p "pn_find"=Some AguaCheckerSourceFn1310 -> lookup p "pn_put"=Some AguaCheckerSourceFn1311 ->
 NamePromotionMemoPhysical(heap state)memo ->
 invoke p(exec p findFuel)"pn_find"[encode key;W 0]state=Ok(probeValues,probeMiddle) ->
 invoke p(exec p putFuel)"pn_put"
  [encode key;W 0;encode result;hd(W 0)probeValues;hd(W 0)(tl probeValues)]
  (setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues)=Ok(values,final) ->
 exists found slot steps,
 probeValues=[found;slot;steps] /\ (found=W 0 \/ found=W 1) /\ probeMiddle=state /\
 memoFindModel namePromotionMemoSchema(heap(setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues))
  (encode key)(W 0)=[found;slot;steps] /\
 values=[W 0] /\ locals final=locals(setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues) /\
 NamePromotionMemoPhysical(heap final)(namePromotionMemoBind memo key result) /\
 NameMemoPutEffect(heap state)key result found slot(heap final) /\
 NameMemoWriteFrame(heap state)(heap final).
Proof.
 intros FindLookup PutLookup Physical FindRun PutRun.
 destruct(pn_find_assignment_model p findFuel state key probeValues probeMiddle[2%nat;3%nat;4%nat]FindLookup FindRun)
 as[Middle[Heap Model]].
 destruct Model as[Model Nonempty].
 assert(Shape:exists found slot steps,probeValues=[found;slot;steps] /\ (found=W 0 \/ found=W 1)).
 { destruct(pn_find_actual p findFuel state key probeValues probeMiddle memo FindLookup Physical FindRun)
    as[Same[slot[steps[Miss|Hit]]]].
   - exists(W 0),slot,steps;split;[exact(proj1 Miss)|left;reflexivity].
   - exists(W 1),slot,steps;split;[exact(proj1 Hit)|right;reflexivity]. }
 destruct Shape as[found[slot[steps[Shape Flag]]]];subst probeValues.
 cbn[hd tl]in PutRun.
 assert(AfterProbe:NamePromotionMemoPhysical(heap(setLocs probeMiddle[2%nat;3%nat;4%nat][found;slot;steps]))memo).
 { rewrite Heap;exact Physical. }
 destruct(pn_put_actual p putFuel(setLocs probeMiddle[2%nat;3%nat;4%nat][found;slot;steps])key result
  found slot steps values final memo PutLookup AfterProbe Model PutRun)
 as[Values[Locals[After[Effect Frame]]]].
 rewrite Heap in Effect,Frame.
 exists found,slot,steps;split;[reflexivity|split;[exact Flag|split;[exact Middle|]]].
 split;[exact Model|split;[exact Values|split;[exact Locals|split;[exact After|split;assumption]]]].
Qed.

End AguaLArenaNamePromotionActualReads.
Print Assumptions AguaLArenaNamePromotionActualReads.pn_memo_value_expr_read.
Print Assumptions AguaLArenaNamePromotionActualReads.pn_tier_test_persistent.
Print Assumptions AguaLArenaNamePromotionActualReads.pn_find_assignment_model.
Print Assumptions AguaLArenaNamePromotionActualReads.pn_put_after_assigned_probe.
