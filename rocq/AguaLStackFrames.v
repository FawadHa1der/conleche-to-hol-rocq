(** Concrete RSP arithmetic used by both actual prologue and epilogue.
    Every operation is on the fixed 64-bit word, including wrap semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64CompilerBin X64RegFrame AguaLGenPrimitive AguaLCompileFunction.
Import ListNotations X64Words X64 X64Hoare X64CompilerBin X64RegFrame AguaLGenPrimitive AguaLCompileFunction.
Set Implicit Arguments.
Module AguaLStackFrames.
Theorem allocateFrame_correct F d : Triple (allocateFrame F) (fun t=>t=d)
  (fun t=>RegValue (oneReg RSP) d t RSP (sub (regs d RSP) (W (8*Z.of_nat F)))).
Proof. apply (@aluOp_correct BSub RSP (Imm (8*Z.of_nat F)) _ d (W (8*Z.of_nat F))); reflexivity. Qed.
Theorem releaseFrame_correct F d : Triple (releaseFrame F) (fun t=>t=d)
  (fun t=>RegValue (oneReg RSP) d t RSP (add (regs d RSP) (W (8*Z.of_nat F)))).
Proof. apply (@aluOp_correct BAdd RSP (Imm (8*Z.of_nat F)) _ d (W (8*Z.of_nat F))); reflexivity. Qed.
Lemma sub_add_restore a b : add (sub a b) b=a.
Proof.
  apply U_injective; rewrite add_unsigned,sub_unsigned.
  rewrite Z.add_mod_idemp_l by (unfold wordModulus; lia); replace (U a-U b+U b)%Z with (U a) by ring.
  apply Z.mod_small,U_range.
Qed.
Lemma add_sub_restore a b : sub (add a b) b=a.
Proof.
  apply U_injective; rewrite sub_unsigned,add_unsigned.
  rewrite Zminus_mod_idemp_l by (unfold wordModulus; lia); replace (U a+U b-U b)%Z with (U a) by ring.
  apply Z.mod_small,U_range.
Qed.
Print Assumptions allocateFrame_correct.
End AguaLStackFrames.
