(** Recover exact pool offsets from successful producers. The slice
    bound is conditional only on the RETURNED array lengths, which
    are available at the reached insertion. No old frontier is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinStack AguaLPendingPinPool AguaLArenaGrowthFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLFrontPoolAppendFrame AguaLFrontIdGet AguaLArenaSlots AguaLRomPoolMemory
  AguaLRomPutExecution AguaLCapacityWords AguaLPendingPinScope
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinStack AguaLPendingPinPool AguaLArenaGrowthFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLFrontPoolAppendFrame AguaLFrontIdGet AguaLArenaSlots AguaLRomPoolMemory
  AguaLRomPutExecution AguaLCapacityWords AguaLPendingPinScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinAllocate.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64.

Definition Allocated s n vs t :=
  vs = [poolTop (heap s)] /\ locals t = locals s /\
  (Storage (heap t) ->
    U (poolTop (heap s)) + U n = U (poolTop (heap t))).

Lemma copied m t n :
  PoolRoom m (poolTop m) n ->
  (forall a, List.length (words t a) = List.length (words m a)) ->
  let final := set64 t (tier0 1) (W 0) (add (poolTop m) n) in
  Storage final -> U (poolTop m) + U n = U (poolTop final).
Proof.
  intros Room Sizes final [Small Ctl].
  unfold PoolSmall,final in Small. rewrite !size_set64,!Sizes in Small.
  unfold final in Ctl. rewrite size_set64 in Ctl.
  assert (Top : poolTop final = add (poolTop m) n).
  { unfold final. unfold poolTop at 1. apply read_word_here.
    unfold bound. rewrite zero_unsigned. apply Z.ltb_lt. exact Ctl. }
  rewrite Top. symmetry.
  exact (pool_slice_add_unsigned _ _ (pool_room_small _ _ _ Small Room)).
Qed.

Lemma put k s start n vs t :
  invoke P (exec P k) "rom_put" [start;n] s = Ok (vs,t) ->
  Allocated s n vs t.
Proof.
  intro Run. destruct (rom_put_invoke _ _ _ _ _ _ _ _ _ put_code Run)
    as (Values & Locals & Final & Room). split; [exact Values|split; [exact Locals|]].
  rewrite Final. unfold romPoolMemory.
  exact (copied (heap s) (romPoolCopy (heap s) (bytes (heap s) 244) start n) n Room
    (growth_sizes _ _ _ (rom_pool_copy_growth (heap s) (bytes (heap s) 244) start n))).
Qed.

Lemma size_guards m n :
  (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m))) = false ->
  (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U n) = false ->
  PoolRoom m (poolTop m) n /\ U (poolIndex (poolTop m)) + U n < wordModulus.
Proof.
  intros Base Space. apply Z.ltb_ge in Base,Space.
  pose proof (U_range (len64 m (tierA 0 (poolTier (poolTop m))))) as Limit.
  pose proof (U_range (poolIndex (poolTop m))) as Index.
  rewrite sub_unsigned,Z.mod_small in Space by lia.
  pose proof (observed_length_le (tierA 0 (poolTier (poolTop m))) m).
  unfold PoolRoom. split; lia.
Qed.

Local Opaque bound copy.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem stack fuel s base n vs t :
  invoke P (exec P fuel) "stk_pool" [base;n] s = Ok (vs,t) ->
  Allocated s n vs t.
Proof.
  intro Run.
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
  destruct (size_guards _ _ Base Space) as [Room Limit].
  match type of Body with
  | context [step ?p ?e copy ?mid] =>
      destruct (step p e copy mid) as [[r after]|err] eqn:Walk; cbn [bind] in Body; [|discriminate];
      destruct (loop k (poolTop m) mid r after eq_refl eq_refl eq_refl Limit Walk)
        as (Done & Ptr & N & Frame)
  end.
  subst r. reduce_body Body.
  change (locals after 1%nat = n) in N. rewrite Ptr,N in Body.
  destruct (bound (W 0) (words (heap after) (tier0 1))); reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last t flag.
  cbn [retVal] in Values. rewrite Ptr in Values.
  split; [exact Values|split; [reflexivity|]].
  exact (copied m (heap after) n Room (growth_sizes _ _ _ (proj1 Frame))).
Qed.

End AguaLPendingPinAllocate.
Print Assumptions AguaLPendingPinAllocate.copied
  AguaLPendingPinAllocate.put
  AguaLPendingPinAllocate.size_guards
  AguaLPendingPinAllocate.stack.
