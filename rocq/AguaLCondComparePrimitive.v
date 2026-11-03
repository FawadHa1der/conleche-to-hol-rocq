(** Concrete flag-producing fallback comparisons used by compileC. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompilerCmp AguaLCompilerCompose
  AguaLCompileExpr AguaLCompilerCompare AguaLArithmetic.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompilerCmp AguaLCompilerCompose
  AguaLCompileExpr AguaLCompilerCompare AguaLArithmetic.
Set Implicit Arguments.
Module AguaLCondComparePrimitive.
Definition FlagsFrame allowed d t cc value := Frame allowed d t /\ test cc (status t)=value.
Theorem cmpFlags_correct cc m o d a b wanted :
  operandValue d (RM m)=Some a -> operandValue d o=Some b ->
  test cc (subFlags a b (sub a b))=wanted ->
  Triple [Instruction (Cmp m o)] (fun t=>t=d) (fun t=>FlagsFrame emptyRegion d t cc wanted).
Proof.
  intros A B Value; eapply triple_weaken with (Q:=fun t=>t=setFlags d (subFlags a b (sub a b)));
    [intros t E; exact E| |eapply cmp_operand_correct; eauto].
  intros t E; subst t; split; [apply frame_setFlags|exact Value].
Qed.
Theorem cmpSimple_flags ctx op b code d vb :
  cmpSimple ctx b=Some code -> Ready (leafContext ctx) b d vb ->
  Triple code (fun t=>t=d) (fun t=>FlagsFrame emptyRegion d t (cmpCC op)
    (AguaL.evalCmp op (regs d RAX) vb)).
Proof.
  unfold cmpSimple; destruct (simpleOp (leafContext ctx) b) as [o|] eqn:O.
  - intros C R; inversion C; subst code.
    eapply cmpFlags_correct; [reflexivity|eapply simpleOp_ready; eauto|apply cmpCC_correct].
  - destruct (loadInto (leafContext ctx) RCX b) as [cs|] eqn:L; [|discriminate].
    cbn [option_map]; intros C R; inversion C; subst code.
    intros p h k s K Code E N; subst s.
    eapply loadInto_ready_correct; [exact L|exact R|eapply segment_app_left; exact Code|reflexivity|].
    intros t E; subst t.
    eapply (@cmpFlags_correct (cmpCC op) (Reg RAX) (RM (Reg RCX)) (setReg d RCX vb)
      (regs d RAX) vb (AguaL.evalCmp op (regs d RAX) vb)).
    + cbn [operandValue regs setReg]; now rewrite putReg_other by discriminate.
    + cbn [operandValue regs setReg]; now rewrite putReg_same.
    + apply cmpCC_correct.
    + eapply segment_app_right; exact Code.
    + reflexivity.
    + intros out [F Value].
      assert (Final : FlagsFrame emptyRegion d out (cmpCC op) (AguaL.evalCmp op (regs d RAX) vb)).
      { split; [eapply frame_empty_right; [apply (@frame_setReg emptyRegion d RCX vb); unfold scratch; auto|exact F]|exact Value]. }
      specialize (N out Final); rewrite List.length_app in N; cbn [List.length] in N|-*.
      replace (k+List.length cs+1)%nat with (k+(List.length cs+1))%nat by lia; exact N.
Qed.
Definition reloadCompare tmp := [movRR RCX RAX;movRM RAX (slot RSP tmp);Instruction (Cmp (Reg RAX) (RM (Reg RCX)))].
Definition reloadedCompared d (tmp : Z) va vb := setFlags (setReg (setReg d RCX vb) RAX va) (subFlags va vb (sub va vb)).
Theorem reloadCompare_flags op tmp d va vb :
  load 8 (dmem d) (addr d (slot RSP tmp))=Some (U va) -> regs d RAX=vb ->
  Triple (reloadCompare tmp) (fun t=>t=d)
    (fun t=>FlagsFrame emptyRegion d t (cmpCC op) (AguaL.evalCmp op va vb)).
Proof.
  intros Saved Value p h k t K C Same N; subst t; unfold reloadCompare in C.
  eapply ev_movRR; [eapply segment_instruction; exact C|].
  eapply ev_movRM; [eapply segment_instruction; exact (segment_tail C)| |].
  - cbn [machine dmem setReg]; unfold addr,slot; cbn [base index displacement regs setReg].
    rewrite putReg_other by discriminate; exact Saved.
  - rewrite W_U; eapply ev_cmpRR; [eapply segment_instruction; exact (segment_tail (segment_tail C))|].
    cbn [machine regs setReg]; rewrite putReg_same,putReg_other,putReg_same,Value by discriminate.
    change (Eventually (hostExecutable h) K (State (reloadedCompared d tmp va vb) (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S k)))))).
    replace (Datatypes.S (Datatypes.S (Datatypes.S k))) with (k+3)%nat by lia; apply N; split.
    + constructor; unfold reloadedCompared; cbn [regs dmem zmms setFlags setReg]; try reflexivity.
      intros r Free; unfold scratch in Free; repeat rewrite putReg_other by tauto; reflexivity.
    + apply cmpCC_correct.
Qed.
Print Assumptions reloadCompare_flags.
End AguaLCondComparePrimitive.
