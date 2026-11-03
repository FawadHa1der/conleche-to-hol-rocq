(** Actual comparison-value materialization and condition polarity used by
    compileE/compileC. Signed comparisons use the proved overflow-aware flags. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Frames AguaL AguaLCompilerCmp AguaLCompilerCompose.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLCompilerCmp AguaLCompilerCompose.
Set Implicit Arguments.
Module AguaLCompilerBool.
Definition negCC c := match c with
  | CO=>CNO | CNO=>CO | CB=>CAE | CAE=>CB | CE=>CNE | CNE=>CE | CBE=>CA | CA=>CBE
  | CS=>CNS | CNS=>CS | CP=>CNP | CNP=>CP | CL=>CGE | CGE=>CL | CLE=>CG | CG=>CLE end.
Lemma test_negCC c f : test (negCC c) f=negb (test c f).
Proof.
  destruct f as [cf pf af zf sf ofl]. destruct c,cf,pf,zf,sf,ofl; reflexivity.
Qed.
Definition polarityCC c (pol : bool) := if pol then cmpCC c else negCC (cmpCC c).
Lemma polarityCC_correct c pol a b :
  test (polarityCC c pol) (subFlags a b (sub a b))=Bool.eqb (AguaL.evalCmp c a b) pol.
Proof.
  destruct pol; cbn [polarityCC]; rewrite ?test_negCC,cmpCC_correct;
  destruct (AguaL.evalCmp c a b); reflexivity.
Qed.
Definition boolWord (b : bool) := if b then W 1 else W 0.
Definition cmpValueCode c : list directive := [
  Instruction (Cmp (Reg RAX) (RM (Reg RCX)));
  Instruction (Mov64 (Reg RAX) (Imm 0));
  Instruction (Mov64 (Reg RDX) (Imm 1));
  Instruction (Cmov (cmpCC c) RAX (Reg RDX))].
Definition cmpValueResult c d :=
  let f:=subFlags (regs d RAX) (regs d RCX) (sub (regs d RAX) (regs d RCX)) in
  setReg (setReg (setReg (setFlags d f) RAX (W 0)) RDX (W 1)) RAX
    (boolWord (AguaL.evalCmp c (regs d RAX) (regs d RCX))).
Lemma cmpValue_frame c d :
  ValueFrame emptyRegion d (cmpValueResult c d)
    (boolWord (AguaL.evalCmp c (regs d RAX) (regs d RCX))).
Proof.
  constructor; [constructor|]; unfold cmpValueResult; cbn [regs dmem zmms setReg setFlags];
    try reflexivity.
  - intros r H; unfold scratch in H. repeat rewrite putReg_other by tauto; reflexivity.
Qed.
Theorem cmpValueCode_correct c d :
  Triple (cmpValueCode c) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t
      (boolWord (AguaL.evalCmp c (regs d RAX) (regs d RCX)))).
Proof.
  intros p h k s K C E N; subst s; unfold cmpValueCode in C.
  eapply ev_cmpRR; [eapply segment_instruction; exact C|].
  eapply ev_movRI; [eapply segment_instruction; exact (segment_tail C)|].
  eapply ev_movRI; [eapply segment_instruction; exact (segment_tail (segment_tail C))|].
  eapply ev_cmovRR; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail C)))|].
  cbn [machine status setReg setFlags regs].
  rewrite cmpCC_correct,putReg_same,putReg_other,putReg_same by discriminate.
  change (Eventually (hostExecutable h) K
    (State (cmpValueResult c d) (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k))))))).
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) with (k+4)%nat by lia.
  apply N,cmpValue_frame.
Qed.
Definition cmpBranchCode c pol label : list directive := [
  Instruction (Cmp (Reg RAX) (RM (Reg RCX)));
  Instruction (JumpIf (polarityCC c pol) label)].
Theorem cmpBranchCode_correct p (h : Host p) k c pol label d Q :
  Segment p k (cmpBranchCode c pol label) ->
  let compared:=setFlags d (subFlags (regs d RAX) (regs d RCX) (sub (regs d RAX) (regs d RCX))) in
  Eventually (hostExecutable h) Q (State compared
    (if Bool.eqb (AguaL.evalCmp c (regs d RAX) (regs d RCX)) pol
     then labels (hostExecutable h) label else addrOf h (Datatypes.S (Datatypes.S k)))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C; cbn zeta; intro N; unfold cmpBranchCode in C.
  eapply ev_cmpRR; [eapply segment_instruction; exact C|].
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine status setFlags]; rewrite polarityCC_correct; exact N.
Qed.
Print Assumptions cmpValueCode_correct.
Print Assumptions cmpBranchCode_correct.
End AguaLCompilerBool.
