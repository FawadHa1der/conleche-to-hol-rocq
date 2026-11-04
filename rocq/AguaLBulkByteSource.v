(** Register-precise source-length and source-base instructions shared by
    bulk copying and scanning. Both owned byte arrays and ROM are covered. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Hoare X64Frames X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLGenObserve AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Proofs X64Hoare X64Frames X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLGenObserve AguaLLoadResultStep.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBulkByteSource.
Lemma source_length_unsigned ctx w l d s : SourceFacts ctx w l d s -> U (W (sourceLength l s))=sourceLength l s.
Proof.
  intro Facts; destruct (@source_parts ctx w l d s Facts) as [Fit Data]; rewrite U_W; apply Z.mod_small.
  unfold sourceLength in *; lia.
Qed.
Theorem source_length_value ctx w l d s r : SourceFacts ctx w l d s ->
  Triple [srcLen ctx r s] (fun t=>t=d) (fun t=>RegValue (oneReg r) d t r (W (sourceLength l s))).
Proof.
  intro Facts; destruct s as [a|bs].
  - eapply move_operand_reg; change (option_map W (load 8 (dmem d) (descriptor d (bytesLength ctx a)))=Some (W (sourceLength l (AguaL.ArrBytes a)))).
    rewrite (byteLengthReads Facts); reflexivity.
  - eapply move_operand_reg; cbn [operandValue]; rewrite word_signed_roundtrip; reflexivity.
Qed.
Theorem source_base_value ctx w l d s : SourceFacts ctx w l d s ->
  Triple [srcBase ctx s] (fun t=>t=d) (fun t=>RegValue (oneReg RCX) d t RCX (sourceBaseWord ctx w d s)).
Proof.
  intro Facts; eapply triple_weaken with (Q:=fun t=>t=setReg d RCX (sourceBaseWord ctx w d s));
    [intros t Eq; exact Eq| |exact (@srcBase_correct ctx w l d s Facts)].
  intros t Eq; subst t; apply rv_reg.
Qed.
Lemma source_base_regFrame ctx w d t s A : RegFrame A d t -> ~A R15 ->
  sourceBaseWord ctx w t s=sourceBaseWord ctx w d s.
Proof. intros Frame Free; destruct s; [reflexivity|eapply descriptor_regFrame; [exact Frame|exact Free]]. Qed.
Print Assumptions source_length_value.
Print Assumptions source_base_value.
End AguaLBulkByteSource.
