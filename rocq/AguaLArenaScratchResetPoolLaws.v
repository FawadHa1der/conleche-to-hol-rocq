(** Initial persistent-slice bounds for the restored pool frontier, and the
    PT0 check from the actual zero-reset top step. No old scratch lifetime
    or CoreModeOK preservation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLArenaNameStringSlices AguaLFrontStrPutPool
  AguaLBceState AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLArenaNameStringSlices AguaLFrontStrPutPool
  AguaLBceState AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetPoolLaws.
Definition scratchPersistentTop m :=
  if eqb(poolTier(poolTop m))(W 0) then poolTop m else poolSavedTop m.
Local Opaque U W add sub.
Lemma scratch_pool_low_iff value :
  eqb(poolTier value)(W 0)=true <-> U value<1099511627776.
Proof.
  split;intro Low.
  - apply eqb_spec in Low.
    pose proof(pool_tier_unsigned value)as Divide;rewrite Low,zero_unsigned in Divide.
    pose proof(Z.div_mod(U value)1099511627776 ltac:(lia)).
    pose proof(Z.mod_pos_bound(U value)1099511627776 ltac:(lia));lia.
  - apply eqb_spec,U_injective;rewrite pool_tier_unsigned,zero_unsigned.
    apply Z.div_small;pose proof(U_range value);lia.
Qed.
Theorem scratch_persistent_top_room m : PoolOK m ->
  U(scratchPersistentTop m)<=Z.of_nat(List.length(words m(tier0 0))) /\
  U(scratchPersistentTop m)<1099511627776.
Proof.
  intro OK;pose proof(pool_ok_small m OK)as[LowSize HighSize].
  destruct OK as[Ctl[Cap[Top[Saved Room]]]].
  unfold scratchPersistentTop;destruct(eqb(poolTier(poolTop m))(W 0))eqn:Low.
  - pose proof(proj1(scratch_pool_low_iff(poolTop m))Low)as Small.
    apply eqb_spec in Low.
    assert(Index:poolIndex(poolTop m)=poolTop m).
    { apply U_injective;rewrite pool_index_unsigned;apply Z.mod_small;
        pose proof(U_range(poolTop m));lia. }
    rewrite Low,Index in Room;unfold tierA in Room;rewrite zero_unsigned in Room.
    split;[exact Room|exact Small].
  - assert(High:1099511627776<=U(poolTop m)).
    { destruct(Z_lt_ge_dec(U(poolTop m))1099511627776)as[Small|Large];[|lia].
      pose proof(proj2(scratch_pool_low_iff(poolTop m))Small)as Contradiction;
        rewrite Low in Contradiction;discriminate. }
    destruct Saved as[Impossible|Bound];[lia|split;lia].
Qed.
Theorem scratch_persistent_slice_frontier m offset length :
  PoolOK m -> RecordSliceLive m(W 0)offset length ->
  U offset+U length<=U(scratchPersistentTop m) /\
  U(scratchPersistentTop m)<1099511627776.
Proof.
  intros OK[[Bound Lifetime]Persistent].
  pose proof(scratch_persistent_top_room m OK)as[Room Small].
  split;[|exact Small].
  unfold scratchPersistentTop;destruct(eqb(poolTier(poolTop m))(W 0))eqn:Low;
    [exact Bound|].
  assert(High:1099511627776<=U(poolTop m)).
  { destruct(Z_lt_ge_dec(U(poolTop m))1099511627776)as[L|H];[|lia].
    pose proof(proj2(scratch_pool_low_iff(poolTop m))L)as E;rewrite Low in E;discriminate. }
  specialize(Persistent eq_refl);destruct Lifetime as[OldLow|[Scratch|Saved]];lia.
Qed.

Lemma scratch_finish_zero_pt0_room p k s r t : locals s 0=W 0 ->
  step p k scratchFinishTop s=Ok(r,t) -> bound(W 0)(words(heap s)(tier0 62))=true.
Proof.
  intros Flag Run;unfold scratchFinishTop in Run.
  cbn[step evalC evalE evalCmp bind]in Run;rewrite Flag,eqb_refl in Run.
  cbn[negb step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 62)(W 0))as[top|error]eqn:Read;
    cbn[bind]in Run;[|discriminate].
  unfold bound;apply Z.ltb_lt;exact(@ld64_bound _ _ _ _ Read).
Qed.
Local Opaque scratchFinishTop.
Theorem scratch_top_zero_pt0_room p k s r t : locals s 0=W 0 ->
  step p k scratchTop s=Ok(r,t) -> bound(W 0)(words(heap s)(tier0 62))=true.
Proof.
  intros Flag Run;unfold scratchTop in Run;cbn[step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Read;
    cbn[bind step evalC evalE evalCmp setLoc heap locals Nat.eqb]in Run;[|discriminate].
  destruct(eqb(evalBin BShr top(W 40))(W 0))eqn:Save.
  - cbn[step evalE bind setLoc heap locals Nat.eqb]in Run.
    destruct(bound(W 0)(words(heap s)(tier0 62)))eqn:Room;
      cbn[bind]in Run;[reflexivity|discriminate].
  - cbn[step bind]in Run.
    exact(scratch_finish_zero_pt0_room p k(setLoc s 2 top)r t Flag Run).
Qed.

(** These are explicit access guards for the pure memory counterpart. The
    theorem above obtains PT0's guard from actual top-step success; composition
    with the complete invoke and its earlier phases remains a separate lemma. *)
Lemma scratch_saved_frontier m : bound(W 0)(words m(tier0 62))=true ->
  poolSavedTop(scratchSavedMemory m)=scratchPersistentTop m.
Proof.
  intro Room;unfold scratchSavedMemory,scratchPersistentTop,poolTop,poolTier.
  destruct(eqb _ _)eqn:Low;[|reflexivity].
  unfold poolSavedTop;rewrite read_word_set64,eqb_refl,Room;reflexivity.
Qed.
Theorem scratch_top_zero_frontiers m :
  bound(W 0)(words m(tier0 1))=true ->
  bound(W 0)(words m(tier0 62))=true ->
  poolTop(scratchTopMemory m(W 0))=scratchPersistentTop m /\
  poolSavedTop(scratchTopMemory m(W 0))=scratchPersistentTop m.
Proof.
  intros Ctl Pt0.
  assert(SavedCtl:bound(W 0)(words(scratchSavedMemory m)(tier0 1))=true).
  { unfold scratchSavedMemory;destruct(eqb _ _);[|exact Ctl].
    unfold bound;rewrite size_set64;exact Ctl. }
  unfold scratchTopMemory;rewrite eqb_refl;cbn[negb].
  split.
  - unfold poolTop;rewrite read_word_set64,eqb_refl,SavedCtl.
    change(poolSavedTop(scratchSavedMemory m)=scratchPersistentTop m).
    apply scratch_saved_frontier;exact Pt0.
  - unfold poolSavedTop;rewrite read_word_set64_other by discriminate.
    change(poolSavedTop(scratchSavedMemory m)=scratchPersistentTop m).
    apply scratch_saved_frontier;exact Pt0.
Qed.
Theorem scratch_top_zero_persistent_slice m offset length :
  PoolOK m -> RecordSliceLive m(W 0)offset length ->
  bound(W 0)(words m(tier0 1))=true ->
  bound(W 0)(words m(tier0 62))=true ->
  RecordSliceLive(scratchTopMemory m(W 0))(W 0)offset length.
Proof.
  intros OK Live Ctl Pt0.
  destruct(scratch_persistent_slice_frontier m offset length OK Live)as[Bound Small].
  destruct(scratch_top_zero_frontiers m Ctl Pt0)as[Top Saved].
  destruct Live as[Old Persistent];split;[|exact Persistent].
  unfold PoolSliceLive;rewrite Top;split;[exact Bound|left;exact Small].
Qed.

Local Transparent U W add sub.
Definition poolWithoutPT0 := Mem(fun _=>[])
  (fun a=>if tierEq a(tier0 1)then[W 0]else[])(fun _=>W 0).
Theorem pool_ok_does_not_supply_PT0_room :
  PoolOK poolWithoutPT0 /\ bound(W 0)(words poolWithoutPT0(tier0 62))=false.
Proof.
  split.
  - apply pool_zero.
    + unfold PoolSmall,poolWithoutPT0;vm_compute;split;reflexivity.
    + vm_compute;reflexivity.
    + reflexivity.
  - reflexivity.
Qed.
End AguaLArenaScratchResetPoolLaws.
Print Assumptions AguaLArenaScratchResetPoolLaws.scratch_persistent_slice_frontier.
Print Assumptions AguaLArenaScratchResetPoolLaws.scratch_top_zero_pt0_room.
Print Assumptions AguaLArenaScratchResetPoolLaws.scratch_top_zero_frontiers.
Print Assumptions AguaLArenaScratchResetPoolLaws.scratch_top_zero_persistent_slice.
Print Assumptions AguaLArenaScratchResetPoolLaws.pool_ok_does_not_supply_PT0_room.
