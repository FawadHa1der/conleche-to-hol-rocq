(** PoolOK and persistent slice liveness after the complete zero reset.
    The successful-call corollaries obtain both access guards from execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaNameStringSlices AguaLFrontStrPutPool
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaNameStringSlices AguaLFrontStrPutPool
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetPoolResult.
Local Opaque U W.
Theorem scratch_reset_zero_pool_ok m : PoolOK m ->
  bound(W 62)(words m(tier0 1))=true -> bound(W 0)(words m(tier0 62))=true ->
  PoolOK(scratchResetMemory m(W 0)).
Proof.
  intros OK Ctl Pt0.
  pose proof(pool_ok_small m OK)as Small.
  destruct(scratch_persistent_top_room m OK)as[Room Low].
  destruct(scratch_reset_zero_frontiers m Ctl Pt0)as[Top Saved].
  pose proof(proj1(scratch_reset_frame m(W 0)))as Sizes.
  assert(Capacity:poolCapacity(scratchResetMemory m(W 0))=poolCapacity m).
  { unfold poolCapacity;rewrite !Sizes;reflexivity. }
  assert(Index:poolIndex(scratchPersistentTop m)=scratchPersistentTop m).
  { apply U_injective;rewrite pool_index_unsigned;apply Z.mod_small;
      pose proof(U_range(scratchPersistentTop m));lia. }
  assert(Tier:poolTier(scratchPersistentTop m)=W 0).
  { apply eqb_spec;apply(proj2(scratch_pool_low_iff(scratchPersistentTop m)));exact Low. }
  destruct OK as[CtlSize[Cap[OldTop[OldSaved OldRoom]]]].
  unfold PoolOK;rewrite Capacity,Top,!Sizes.
  split;[exact CtlSize|];split;[exact Cap|].
  split;[rewrite(pool_capacity_small m Small);lia|].
  split;[left;exact Low|].
  rewrite Index,Tier;exact Room.
Qed.
Theorem scratch_reset_zero_persistent_slice m offset length : PoolOK m ->
  RecordSliceLive m(W 0)offset length ->
  bound(W 62)(words m(tier0 1))=true -> bound(W 0)(words m(tier0 62))=true ->
  RecordSliceLive(scratchResetMemory m(W 0))(W 0)offset length.
Proof.
  intros OK Live Ctl Pt0.
  destruct(scratch_persistent_slice_frontier m offset length OK Live)as[Bound Small].
  destruct(scratch_reset_zero_frontiers m Ctl Pt0)as[Top Saved].
  destruct Live as[Old Persistent];split;[|exact Persistent].
  unfold PoolSliceLive;rewrite Top;split;[exact Bound|left;exact Small].
Qed.
Theorem scratch_reset_success_pool_ok p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset -> PoolOK(heap s) ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) -> PoolOK(heap final).
Proof.
  intros Code OK Run.
  pose proof(scratch_reset_zero_pt0_room p fuel s values final Code Run)as Pt0.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)as[Values[Final Ctl]].
  subst final;cbn[setHeap heap];apply scratch_reset_zero_pool_ok;assumption.
Qed.
Theorem scratch_reset_success_persistent_slice p fuel s values final offset length :
  lookup p "scratch_reset"=Some exactScratchReset -> PoolOK(heap s) ->
  RecordSliceLive(heap s)(W 0)offset length ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  RecordSliceLive(heap final)(W 0)offset length.
Proof.
  intros Code OK Live Run.
  pose proof(scratch_reset_zero_pt0_room p fuel s values final Code Run)as Pt0.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)as[Values[Final Ctl]].
  subst final;cbn[setHeap heap];apply scratch_reset_zero_persistent_slice;assumption.
Qed.
End AguaLArenaScratchResetPoolResult.
Print Assumptions AguaLArenaScratchResetPoolResult.scratch_reset_success_pool_ok.
Print Assumptions AguaLArenaScratchResetPoolResult.scratch_reset_success_persistent_slice.
