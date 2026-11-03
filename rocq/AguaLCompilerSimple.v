(** Complete binSimple optimization selector from the pinned compiler. The
    power-of-two test uses binary integers; log2_nat proves its correspondence
    with the upstream natural-number test. Every selected block is proved. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Frames X64CompilerBin AguaL AguaLCompilerLeaf AguaLCompilerCompose
  AguaLOperands AguaLCompilerDirect AguaLCompilerShift.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  X64CompilerBin AguaLCompilerLeaf AguaLCompilerCompose AguaLOperands
  AguaLCompilerDirect AguaLCompilerShift.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerSimple.
Definition loadBin ctx op b := option_map (fun c=>c++binCode op) (loadInto ctx RCX b).
Definition binSimpleGeneral ctx op b :=
  match (match simpleOp ctx b with Some o=>binDirect op o | None=>None end) with
  | Some i=>Some [Instruction i] | None=>loadBin ctx op b end.
Definition binSimple ctx op b := match op,b with
  | BShl,AguaL.Const w=>Some [Instruction (shiftImmediate true (U w mod 64))]
  | BShr,AguaL.Const w=>Some [Instruction (shiftImmediate false (U w mod 64))]
  | BMul,AguaL.Const w=>if U w =? 2^Z.log2 (U w)
    then Some [Instruction (shiftImmediate true (Z.log2 (U w)))] else loadBin ctx BMul b
  | _,_=>binSimpleGeneral ctx op b end.

Theorem loadBin_correct ctx op b code l d vb :
  loadBin ctx op b=Some code -> AguaL.evalE b l=AguaL.Ok vb -> Represents ctx l d ->
  Triple code (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) vb)).
Proof.
  unfold loadBin; destruct (loadInto ctx RCX b) as [cs|] eqn:L; [|discriminate].
  cbn [option_map]; intros C V R; inversion C; subst code.
  intros p h k s K H E N; subst s.
  eapply loadInto_correct; [exact L|exact V|exact R|eapply segment_app_left; exact H|reflexivity|].
  intros t E; subst t. eapply binCode_correct; [eapply segment_app_right; exact H|].
  intros u B.
  pose proof (frame_binResult emptyRegion B) as [F W].
  assert (VR : ValueFrame emptyRegion d u (evalBin op (regs d RAX) vb)).
  { constructor.
    - eapply frame_weaken; [|eapply frame_trans; [apply (@frame_setReg emptyRegion d RCX vb); unfold scratch; auto|exact F]].
      unfold union,emptyRegion; tauto.
    - cbn [regs setReg] in W. rewrite putReg_same,putReg_other in W by discriminate; exact W. }
  specialize (N u VR). rewrite List.length_app in N.
  replace (k+(List.length cs+List.length (binCode op)))%nat with
    (k+List.length cs+List.length (binCode op))%nat in N by lia; exact N.
Qed.
Theorem binSimpleGeneral_correct ctx op b code l d vb :
  binSimpleGeneral ctx op b=Some code -> AguaL.evalE b l=AguaL.Ok vb -> Represents ctx l d ->
  Triple code (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) vb)).
Proof.
  unfold binSimpleGeneral; destruct (simpleOp ctx b) as [o|] eqn:O.
  - destruct (binDirect op o) as [i|] eqn:I.
    + intros C V R; inversion C; subst code. eapply binDirect_correct; [exact I|].
      eapply simpleOp_correct; eauto.
    + apply loadBin_correct.
  - apply loadBin_correct.
Qed.
Theorem binSimple_correct ctx op b code l d vb :
  binSimple ctx op b=Some code -> AguaL.evalE b l=AguaL.Ok vb -> Represents ctx l d ->
  Triple code (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) vb)).
Proof.
  destruct op; destruct b; cbn [binSimple];
    try apply binSimpleGeneral_correct.
  - destruct (U w =? 2^Z.log2 (U w)) eqn:E.
    + intros C V R; inversion C; subst code. cbn [AguaL.evalE] in V; inversion V; subst vb.
      apply multiply_power_of_two_correct,Z.eqb_eq,E.
    + apply loadBin_correct.
  - intros C V R; inversion C; subst code. cbn [AguaL.evalE] in V; inversion V; subst vb.
    change (Triple [Instruction (shiftImmediate true (U w mod 64))] (fun t=>t=d)
      (fun t=>ValueFrame emptyRegion d t (shifted true (regs d RAX) (U w)))).
    rewrite <-(shifted_mod true (regs d RAX) (U w)); apply shiftImmediate_correct.
  - intros C V R; inversion C; subst code. cbn [AguaL.evalE] in V; inversion V; subst vb.
    change (Triple [Instruction (shiftImmediate false (U w mod 64))] (fun t=>t=d)
      (fun t=>ValueFrame emptyRegion d t (shifted false (regs d RAX) (U w)))).
    rewrite <-(shifted_mod false (regs d RAX) (U w)); apply shiftImmediate_correct.
Qed.
Print Assumptions binSimple_correct.
End AguaLCompilerSimple.
