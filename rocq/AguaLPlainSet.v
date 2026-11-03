(** Fallback assignment: evaluate with compileE then write the selected local.
    Physical ownership survives all expression instructions, including spills. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64MemoryOwnership X64Ownership X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLGenObserve AguaLExprContract AguaLExprCorrect AguaLExprErrors
  AguaLCompileContext AguaLSetSelectors AguaLLocalTarget AguaLLocalUpdate AguaLGenContract.
Import ListNotations X64 X64Hoare X64MemoryOwnership X64Ownership X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenObserve AguaLExprContract AguaLExprCorrect AguaLExprErrors
  AguaLCompileContext AguaLSetSelectors AguaLLocalTarget AguaLLocalUpdate.
Set Implicit Arguments.
Module AguaLPlainSet.
Lemma local_update_weaken A B A' B' c x d v t : (forall r,A r -> A' r) -> (forall q,B q -> B' q) ->
  LocalUpdateResult A B c x d v t -> LocalUpdateResult A' B' c x d v t.
Proof.
  intros Regs Mem Update; constructor; [|exact (local_update_value Update)].
  eapply full_weaken with (A:=regUnion A (localRegisters c x)) (B:=union B (localRegion c x d)); [intros r [R|R]; [left; apply Regs,R|right; exact R]|
    intros q [Q|Q]; [left; apply Mem,Q|right; exact Q]|exact (local_update_frame Update)].
Qed.
Lemma localOwned_keeps_frame A c x d t : Frame A d t -> Keeps d t -> localOwned c x d -> localOwned c x t.
Proof.
  intros F Keep Owned; unfold localOwned in *; destruct (lookupAlloc x (allocation c)); [exact I|].
  assert (Addr : addr t (localSlot x)=addr d (localSlot x)).
  { unfold localSlot,slot,addr; cbn [base index displacement]; rewrite (frame_rsp F); reflexivity. }
  rewrite Addr; eapply ownership_load; [exact Keep|exact Owned].
Qed.
Theorem plainSet_correct c w l d x e v budget : AguaL.evalE e l=AguaL.Ok v ->
  Pre (exprContext c) w l d e 0 budget -> localOwned c x d ->
  Triple (plainSet c x e) (fun t=>t=d)
    (fun t=>LocalUpdateResult scratch (footprint (exprContext c) d e 0) c x d v t).
Proof.
  intros Eval P Owned; unfold plainSet.
  eapply AguaLGenContract.AguaLGenContract.triple_bind;
    [eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|exact (@compileE_correct (exprContext c) w l e 0 budget d v Eval P)]|].
  intros mid [V Keep]; eapply triple_weaken; [intros t Eq; exact Eq| |eapply storeRax_correct;
    [exact (value_rax V)|eapply localOwned_keeps_frame; [exact (value_frame V)|exact Keep|exact Owned]]].
  intros t Store; eapply local_after_fullFrame; [apply full_from_memory; [auto|exact (value_frame V)]|
    unfold scratch; intuition discriminate|exact Store].
Qed.
Theorem plainSet_error c w l d x e err budget : AguaL.evalE e l=AguaL.Error err ->
  Pre (exprContext c) w l d e 0 budget -> Exits (plainSet c x e) "ca_error"%string (fun t=>t=d).
Proof. intros Eval P; unfold plainSet; apply exits_suffix; eapply compileE_error_correct; [exact Eval|exact P]. Qed.
Print Assumptions plainSet_correct.
End AguaLPlainSet.
