(** The same successful stack loop fills either tier. The local
    bound provided by the reached ls_push suffices for reading
    back all words of the published vector. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaWriteRecordValue AguaLArenaSlots
  AguaLArenaGrowthFrame AguaLFrontPoolRoom AguaLFrontPoolAppendFrame
  AguaLFrontStrPutPool AguaLFrontIdGet
  AguaLPendingPinStack AguaLPendingPinAllocate AguaLArenaWriteRecord AguaLPendingTempListAfterRomStack AguaLPendingTempListAfterRomCopy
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
Module AguaLPendingTempListScratchStack.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Payload := AguaLPendingTempListFresh.Payload.
Definition Fits top n := U (poolIndex top) + U n <= 1099511627776.
Lemma filled m top n : Fits top n -> AguaLPendingTempListAfterRomCopy.Prefix m top n -> Payload m top n.
Proof.
  intros Limit All. apply AguaLPendingTempListCopy.payload. intros j Bound.
  assert (Index : U (W j) < U n).
  { rewrite U_W,Z.mod_small by (pose proof (U_range n);lia). lia. }
  assert (Room : U (poolIndex top) + U (W j) < 1099511627776) by
    (unfold Fits in Limit;lia).
  unfold poolRead. rewrite (pool_slice_tier _ _ Room),(pool_slice_index _ _ Room).
  exact (All _ Index).
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Local Opaque copy.
Theorem stack fuel s base n vs t :
  Narrow (heap s) ->
  invoke P (exec P fuel) "stk_pool" [base;n] s = Ok (vs,t) ->
  vs = [poolTop (heap s)] /\
  (Fits (poolTop (heap s)) n -> Payload (heap t) (poolTop (heap s)) n).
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
      pose proof (AguaLPendingTempListAfterRomCopy.loop k (poolTop m) mid r after eq_refl eq_refl Stack (AguaLPendingTempListAfterRomCopy.empty _ _) Walk) as Copied;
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
End AguaLPendingTempListScratchStack.
Print Assumptions AguaLPendingTempListScratchStack.filled AguaLPendingTempListScratchStack.stack.
