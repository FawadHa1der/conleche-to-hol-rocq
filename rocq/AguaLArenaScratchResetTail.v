(** Every epoch/count/top store is derived from its actual successful step.
    Saving PT0 and restoring CTL[0] are retained, including scratch_reset(0). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetVacate.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetVacate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetTail.
Local Opaque U W add sub.
Lemma scratch_zero_ctl_run p k controls tail s r t :
  step p k(scratchZeroCtl controls tail)s=Ok(r,t) ->
  step p k tail(setHeap s(scratchZeroCtlMemory controls(heap s)))=Ok(r,t).
Proof.
  revert s;induction controls as[|index rest IH];intros s Run.
  - destruct s;exact Run.
  - cbn[scratchZeroCtl step evalE bind]in Run.
    destruct(bound(W index)(words(heap s)(tier0 1)))eqn:Inside;
      cbn[bind]in Run;[|discriminate].
    specialize(IH _ Run);cbn[setHeap heap locals]in IH.
    exact IH.
Qed.

Lemma scratch_finish_top_success p k s r t :
  step p k scratchFinishTop s=Ok(r,t) ->
  r=Returned[W 0] /\ heap t=
    set64(heap s)(tier0 1)(W 0)
      (if negb(eqb(locals s 0)(W 0)) then scratchPoolBase
       else readWord(heap s)(tier0 62)(W 0)).
Proof.
  intro Run;unfold scratchFinishTop in Run.
  cbn[step evalC evalE evalCmp bind]in Run.
  destruct(negb(eqb(locals s 0)(W 0)))eqn:Flag;cbn[step evalE bind]in Run.
  - destruct(bound(W 0)(words(heap s)(tier0 1)))eqn:Inside;
      cbn[bind step evalArgs evalE]in Run;[|discriminate].
    inversion Run;subst;split;reflexivity.
  - destruct(ld64(heap s)(tier0 62)(W 0))as[top|error]eqn:Top;
      cbn[bind]in Run;[|discriminate].
    destruct(bound(W 0)(words(heap s)(tier0 1)))eqn:Inside;
      cbn[bind step evalArgs evalE]in Run;[|discriminate].
    inversion Run;subst;split;[reflexivity|].
    now rewrite(scratch_load_value _ _ _ _ Top).
Qed.

Local Opaque scratchFinishTop.
Theorem scratch_top_success p k s r t :
  step p k scratchTop s=Ok(r,t) ->
  r=Returned[W 0] /\ heap t=scratchTopMemory(heap s)(locals s 0).
Proof.
  intro Run;unfold scratchTop in Run.
  cbn[step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Top;
    cbn[bind step evalC evalE evalCmp setLoc locals heap Nat.eqb]in Run;[|discriminate].
  pose proof(scratch_load_value _ _ _ _ Top)as Value.
  destruct(eqb(evalBin BShr top(W 40))(W 0))eqn:Save.
  - cbn[step evalE bind setLoc heap locals Nat.eqb]in Run.
    destruct(bound(W 0)(words(heap s)(tier0 62)))eqn:Room;
      cbn[bind]in Run;[|discriminate].
    destruct(scratch_finish_top_success p k _ r t Run)as[Signal Memory].
    split;[exact Signal|];unfold scratchTopMemory,scratchSavedMemory.
    rewrite Value,Save;exact Memory.
  - cbn[step bind]in Run.
    destruct(scratch_finish_top_success p k _ r t Run)as[Signal Memory].
    split;[exact Signal|];unfold scratchTopMemory,scratchSavedMemory.
    rewrite Value,Save;exact Memory.
Qed.

Local Opaque scratchTop scratchCounts.
Theorem scratch_tail_success p k s r t :
  step p k scratchTail s=Ok(r,t) ->
  r=Returned[W 0] /\ heap t=scratchTailMemory(heap s)(locals s 0).
Proof.
  unfold scratchTail,scratchTailMemory,scratchMemoryA.
  generalize scratchCounts as controls; intros controls Run.
  cbn[step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 1)(W 62))as[base|error]eqn:Base;
    cbn[bind step evalE evalBin setLoc heap locals Nat.eqb]in Run;[|discriminate].
  destruct(bound(W 62)(words(heap s)(tier0 1)))eqn:Epoch;
    cbn[bind step evalE setLoc setHeap heap locals Nat.eqb]in Run;[|discriminate].
  destruct(bound(W 1)(words(set64(heap s)(tier0 1)(W 62)
    (add base scratchEpochStep))(tier0 1)))eqn:Flag;
    cbn[bind]in Run;[|discriminate].
  apply scratch_zero_ctl_run in Run.
  destruct(scratch_top_success p k _ r t Run)as[Signal Memory].
  split;[exact Signal|].
  cbn[setHeap setLoc locals heap Nat.eqb]in Memory.
  rewrite(scratch_load_value _ _ _ _ Base);exact Memory.
Qed.
End AguaLArenaScratchResetTail.
Print Assumptions AguaLArenaScratchResetTail.scratch_tail_success.
