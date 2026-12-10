(** Initial persistent-slice bounds for the restored pool frontier, and the
    PT0 check from the actual zero-reset top step. No old scratch lifetime
    or CoreModeOK preservation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLArenaNameStringSlices AguaLFrontStrPutPool
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLArenaNameStringSlices AguaLFrontStrPutPool
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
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
    rewrite Low,Index in Room;split;[exact Room|exact Small].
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

Local Opaque scratchFinishTop.
Lemma scratch_finish_zero_pt0_room p k s r t : locals s 0=W 0 ->
  step p k scratchFinishTop s=Ok(r,t) -> bound(W 0)(words(heap s)(tier0 62))=true.
Proof.
  intros Flag Run;unfold scratchFinishTop in Run.
  cbn[step evalC evalE evalCmp bind]in Run;rewrite Flag,eqb_refl in Run.
  cbn[negb step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 62)(W 0))as[top|error]eqn:Read;
    cbn[bind]in Run;[|discriminate].
  unfold bound;apply Z.ltb_lt;exact(ld64_bound Read).
Qed.
Theorem scratch_top_zero_pt0_room p k s r t : locals s 0=W 0 ->
  step p k scratchTop s=Ok(r,t) -> bound(W 0)(words(heap s)(tier0 62))=true.
Proof.
  intros Flag Run;unfold scratchTop in Run;cbn[step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Read;
    cbn[bind step evalC evalE evalCmp setLoc heap locals]in Run;[|discriminate].
  destruct(eqb(evalBin BShr top(W 40))(W 0))eqn:Save.
  - cbn[step evalE bind setLoc heap locals]in Run.
    destruct(bound(W 0)(words(heap s)(tier0 62)))eqn:Room;
      cbn[bind]in Run;[exact Room|discriminate].
  - cbn[step bind]in Run.
    exact(scratch_finish_zero_pt0_room p k(setLoc s 2 top)r t Flag Run).
Qed.

Definition poolWithoutPT0 := Mem(fun _=>[])
  (fun a=>if tierEq a(tier0 1)then[W 0]else[])(fun _=>W 0).
Theorem pool_ok_does_not_supply_PT0_room :
  PoolOK poolWithoutPT0 /\ bound(W 0)(words poolWithoutPT0(tier0 62))=false.
Proof.
  unfold PoolOK,PoolSmall,poolCapacity,poolTop,poolSavedTop,poolIndex,poolTier,
    poolWithoutPT0,readWord,getD,getZ,bound,evalBin.
  vm_compute;repeat split;lia.
Qed.
End AguaLArenaScratchResetPoolLaws.
Print Assumptions AguaLArenaScratchResetPoolLaws.scratch_persistent_slice_frontier.
Print Assumptions AguaLArenaScratchResetPoolLaws.scratch_top_zero_pt0_room.
Print Assumptions AguaLArenaScratchResetPoolLaws.pool_ok_does_not_supply_PT0_room.
