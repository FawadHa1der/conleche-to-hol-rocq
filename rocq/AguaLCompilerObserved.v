(** The complete binSimple theorem with finite leaf observations. This is the
    form used in the recursive compiler proof after temporary stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Frames X64CompilerBin AguaL AguaLCompilerLeaf AguaLCompilerCompose
  AguaLOperands AguaLCompilerDirect AguaLCompilerShift AguaLCompilerSimple AguaLLeafObservation.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  X64CompilerBin AguaLCompilerLeaf AguaLCompilerCompose AguaLOperands
  AguaLCompilerDirect AguaLCompilerShift AguaLCompilerSimple AguaLLeafObservation.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerObserved.
Theorem loadBin_observed ctx op b code d vb :
  loadBin ctx op b=Some code -> Ready ctx b d vb ->
  Triple code (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) vb)).
Proof.
  unfold loadBin; destruct (loadInto ctx RCX b) as [cs|] eqn:L; [|discriminate].
  cbn [option_map]; intros C R; inversion C; subst code.
  intros p h k s K H E N; subst s.
  eapply loadInto_ready_correct; [exact L|exact R|eapply segment_app_left; exact H|reflexivity|].
  intros t E; subst t. eapply binCode_correct; [eapply segment_app_right; exact H|].
  intros u B. pose proof (frame_binResult emptyRegion B) as [F W].
  assert (VR : ValueFrame emptyRegion d u (evalBin op (regs d RAX) vb)).
  { constructor.
    - eapply frame_weaken; [|eapply frame_trans; [apply (@frame_setReg emptyRegion d RCX vb); unfold scratch; auto|exact F]].
      unfold union,emptyRegion; tauto.
    - cbn [regs setReg] in W. rewrite putReg_same,putReg_other in W by discriminate; exact W. }
  specialize (N u VR). rewrite List.length_app in N.
  replace (k+(List.length cs+List.length (binCode op)))%nat with
    (k+List.length cs+List.length (binCode op))%nat in N by lia; exact N.
Qed.
Theorem binSimpleGeneral_observed ctx op b code d vb :
  binSimpleGeneral ctx op b=Some code -> Ready ctx b d vb ->
  Triple code (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) vb)).
Proof.
  unfold binSimpleGeneral; destruct (simpleOp ctx b) as [o|] eqn:O.
  - destruct (binDirect op o) as [i|] eqn:I.
    + intros C R; inversion C; subst code. eapply binDirect_correct; [exact I|].
      eapply simpleOp_ready; eauto.
    + apply loadBin_observed.
  - apply loadBin_observed.
Qed.
Theorem binSimple_observed ctx op b code d vb :
  binSimple ctx op b=Some code -> Ready ctx b d vb ->
  Triple code (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) vb)).
Proof.
  destruct op; destruct b; cbn [binSimple]; try apply binSimpleGeneral_observed.
  - destruct (U w =? 2^Z.log2 (U w)) eqn:E.
    + intros C R; inversion C; subst code. apply const_ready in R; subst vb.
      apply multiply_power_of_two_correct,Z.eqb_eq,E.
    + apply loadBin_observed.
  - intros C R; inversion C; subst code. apply const_ready in R; subst vb.
    change (Triple [Instruction (shiftImmediate true (U w mod 64))] (fun t=>t=d)
      (fun t=>ValueFrame emptyRegion d t (shifted true (regs d RAX) (U w)))).
    rewrite <-(shifted_mod true (regs d RAX) (U w)); apply shiftImmediate_correct.
  - intros C R; inversion C; subst code. apply const_ready in R; subst vb.
    change (Triple [Instruction (shiftImmediate false (U w mod 64))] (fun t=>t=d)
      (fun t=>ValueFrame emptyRegion d t (shifted false (regs d RAX) (U w)))).
    rewrite <-(shifted_mod false (regs d RAX) (U w)); apply shiftImmediate_correct.
Qed.
Print Assumptions binSimple_observed.
End AguaLCompilerObserved.
