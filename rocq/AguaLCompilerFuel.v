(** Actual ConAgua.Compiler.burnFuel: subtraction on R14 and a carry branch.
    Zero fuel branches to ca_exhausted. A positive counter decreases by one
    without modular underflow. Both paths preserve memory and other registers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerFuel.
Definition burnFuel : list directive := [
  Instruction (Bin Sub (Reg R14) (Imm 1));
  Instruction (JumpIf CB "ca_exhausted")].
Definition burned d :=
  let old:=regs d R14 in let v:=sub old (W 1) in
  setReg (setFlags d (subFlags old (W 1) v)) R14 v.
Lemma empty_carry d : test CB (status (burned d)) = Z.eqb (U (regs d R14)) 0.
Proof.
  unfold burned; cbn [status setReg setFlags]. rewrite cmp_unsigned_below.
  change ((U (regs d R14) <? 1) = (U (regs d R14) =? 0)).
  pose proof (U_range (regs d R14)) as H.
  destruct (U (regs d R14) <? 1) eqn:E.
  - symmetry; apply Z.eqb_eq. apply Z.ltb_lt in E; lia.
  - symmetry; apply Z.eqb_neq. apply Z.ltb_ge in E; lia.
Qed.
Theorem burnFuel_correct p (h : Host p) k d Q : Segment p k burnFuel ->
  Eventually (hostExecutable h) Q (State (burned d)
    (if Z.eqb (U (regs d R14)) 0 then labels (hostExecutable h) "ca_exhausted"
     else addrOf h (Datatypes.S (Datatypes.S k)))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros C K. unfold burnFuel in C.
  eapply ev_subRI; [eapply segment_instruction; exact C|].
  change (Eventually (hostExecutable h) Q (State (burned d) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine]. now rewrite empty_carry.
Qed.
Lemma burned_positive_value d : 0 < U (regs d R14) ->
  U (regs (burned d) R14) = U (regs d R14)-1.
Proof.
  intro H; unfold burned; cbn [regs setReg setFlags]. rewrite putReg_same,sub_unsigned.
  change ((U (regs d R14)-1) mod wordModulus = U (regs d R14)-1).
  apply Z.mod_small. pose proof (U_range (regs d R14)); lia.
Qed.
Lemma burned_frame d r : r <> R14 -> regs (burned d) r = regs d r.
Proof. intro H; unfold burned; cbn [regs setReg setFlags]; apply putReg_other; exact H. Qed.
Lemma burned_memory d : dmem (burned d) = dmem d.
Proof. reflexivity. Qed.
Lemma burned_zmms d : zmms (burned d) = zmms d.
Proof. reflexivity. Qed.
Print Assumptions burnFuel_correct.
End AguaLCompilerFuel.
