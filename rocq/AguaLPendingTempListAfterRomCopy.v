(** Each successful stk_pool iteration extends a narrow prefix.
    Relate it to poolRead only at publication, when the actual slice
    bound is known. No global pool cursor discipline is used. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaWriteRecordValue AguaLArenaSlots
  AguaLArenaGrowthFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame
  AguaLFrontStrPutPool AguaLFrontIdGet
  AguaLPendingPinStack AguaLPendingPinAllocate AguaLArenaWriteRecord AguaLPendingTempListAfterRomStack AguaLPendingTempListAfterCells
  AguaLPendingTempListCopy AguaLPendingTempListFresh AguaLPendingTempHandles
  AguaCheckerSourceProgram AguaCheckerSourcePart048.
Import AguaLPendingPinStack AguaLPendingTempListAfterRomStack AguaLPendingTempHandles AguaLArenaWriteRecord.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaWriteRecordValue AguaLArenaSlots
  AguaLArenaGrowthFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame
  AguaLFrontStrPutPool AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterRomCopy.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.
Local Notation Payload := AguaLPendingTempListFresh.Payload.
Definition Prefix m top n := forall j,
  U j < U n ->
  Low (readWord m (tierA 0 (poolTier top)) (add (poolIndex top) j)).
Lemma empty m top : Prefix m top (W 0).
Proof. intros j Bad. rewrite zero_unsigned in Bad. pose proof (U_range j). lia. Qed.
Lemma filled m top n : Inside top n -> Prefix m top n -> Payload m top n.
Proof.
  intros Limit All. apply AguaLPendingTempListCopy.payload. intros j Bound.
  assert (Index : U (W j) < U n).
  { rewrite U_W,Z.mod_small by (pose proof (U_range n);lia). lia. }
  assert (Room : U (poolIndex top) + U (W j) < 1099511627776).
  { unfold AguaLPendingTempListAfterCells.Inside in Limit. rewrite pool_index_unsigned.
    assert (Order : U top mod 1099511627776 <= U top) by
      (apply Z.mod_le; [exact (proj1 (U_range _))|lia]). lia. }
  unfold poolRead. rewrite (pool_slice_tier _ _ Room),(pool_slice_index _ _ Room).
  exact (All _ Index).
Qed.
Lemma cursor i n : U i < U n -> U (add i (W 1)) = U i + 1.
Proof.
  intro H. rewrite add_unsigned,one_unsigned. apply Z.mod_small.
  pose proof (U_range i). pose proof (U_range n). lia.
Qed.
Definition write m top i x :=
  set64 m (tierA 0 (poolTier top)) (add (poolIndex top) i) x.
Lemma grow m top i n x :
  U i < U n -> Prefix m top i -> Low x ->
  bound (add (poolIndex top) i) (words m (tierA 0 (poolTier top))) = true ->
  Prefix (write m top i x) top (add i (W 1)).
Proof.
  intros Lt Before Small Slot j Hit. rewrite (cursor i n Lt) in Hit.
  destruct (Z.eq_dec (U i) (U j)) as [Same|Other].
  - apply U_injective in Same. subst j. unfold write.
    rewrite read_word_here by exact Slot. exact Small.
  - unfold write. rewrite read_word_set64.
    match goal with
    | |- Low (if ?b then _ else _) => destruct b;[exact Small|apply Before;lia]
    end.
Qed.
Lemma stack_kept m top i x : Narrow m -> Narrow (write m top i x).
Proof.
  intros Good j. unfold write. rewrite read_word_set64_other by discriminate. exact (Good j).
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma loop k top s flag t :
  locals s 4%nat = poolTier top -> locals s 5%nat = poolIndex top ->
  Narrow (heap s) -> Prefix (heap s) top (locals s 3%nat) ->
  step P (exec P k) copy s = Ok (flag,t) ->
  Prefix (heap t) top (locals s 1%nat).
Proof.
  revert s. induction k as [|k IH]; intros s Tier Base Stack Before Body.
  all: unfold copy in Body; reduce_body Body.
  all: destruct (U (locals s 3%nat) <? U (locals s 1%nat)) eqn:Test; reduce_body Body.
  2,4: injection Body as Signal Last; subst flag t; apply Z.ltb_ge in Test;
       intros j Bound;apply Before;lia.
  all: destruct (ld64 (heap s) (tier0 138) (add (locals s 0%nat) (locals s 3%nat)))
    as [v|err] eqn:Read; reduce_body Body; [|discriminate].
  all: rewrite Tier,Base in Body.
  all: destruct (bound (add (poolIndex top) (locals s 3%nat))
    (words (heap s) (tierA 0 (poolTier top)))) eqn:Slot; reduce_body Body; [|discriminate].
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. apply Z.ltb_lt in Test.
    pose proof (AguaLPendingTempListAfterRomStack.read _ _ _ Stack Read) as Small.
    pose proof (grow _ _ _ _ _ Test Before Small Slot) as After.
    match type of Body with
    | step _ _ _ ?mid = _ => specialize (IH mid)
    end.
    cbn [heap locals setHeap setLoc Nat.eqb] in IH.
    exact (IH Tier Base (stack_kept _ _ _ _ Stack) After Body).
Qed.

Local Opaque copy.
Theorem stack fuel s base n vs t :
  Narrow (heap s) ->
  invoke P (exec P fuel) "stk_pool" [base;n] s = Ok (vs,t) ->
  vs = [poolTop (heap s)] /\
  (Inside (poolTop (heap s)) n -> Payload (heap t) (poolTop (heap s)) n).
Proof.
  intros Stack Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ stack_code Run)
    as (flag & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,copy_body in Body.
  cbn [bind step evalC evalCmp evalE evalArgs heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in Body.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read;
    cbn [bind step evalC evalCmp evalE heap locals setLoc Nat.eqb] in Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Value.
  change (poolTop (heap s) = ptr) in Value. subst ptr.
  fold (poolTier (poolTop (heap s))) (poolIndex (poolTop (heap s))) in Body.
  reduce_body Body.
  set (m := heap s) in *.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m)))
    eqn:Base; reduce_body Body; [discriminate|].
  destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U n)
    eqn:Space; reduce_body Body; [discriminate|].
  destruct (AguaLPendingPinAllocate.size_guards _ _ Base Space) as [Room Limit].
  match type of Body with
  | context [step ?p ?e copy ?mid] =>
      destruct (step p e copy mid) as [[r after]|err] eqn:Walk; cbn [bind] in Body; [|discriminate];
      pose proof (loop k (poolTop m) mid r after eq_refl eq_refl Stack (empty _ _) Walk) as Copied;
      destruct (AguaLPendingPinStack.loop k (poolTop m) mid r after eq_refl eq_refl eq_refl Limit Walk)
        as (Done & Ptr & N & Frame)
  end.
  subst r. reduce_body Body.
  change (locals after 1%nat = n) in N. rewrite Ptr,N in Body.
  destruct (bound (W 0) (words (heap after) (tier0 1))); reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last t flag.
  cbn [retVal] in Values. rewrite Ptr in Values.
  split; [exact Values|]. intro Bound.
  change (Payload (set64 (heap after) (tier0 1) (W 0) (add (poolTop m) n)) (poolTop m) n).
  unfold AguaLPendingTempListFresh.Payload.
  rewrite (AguaLPendingTempListFresh.words_same (heap after) _ (poolTop m) n).
  - exact (filled _ _ _ Bound Copied).
  - intro u. apply words_set64_other. discriminate.
Qed.
End AguaLPendingTempListAfterRomCopy.
Print Assumptions AguaLPendingTempListAfterRomCopy.grow
  AguaLPendingTempListAfterRomCopy.loop
  AguaLPendingTempListAfterRomCopy.stack.
