(** Exact CMP/Jcc resource guards of ca_setup, with both taken and fall-through
    outcomes. Flags come from fixed-width subtraction, not abstract tests. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64JumpHoare
  AguaLOperands AguaLCompilerCompare.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64JumpHoare AguaLOperands AguaLCompilerCompare.
Set Implicit Arguments.
Module AguaLAbiGuard.
Definition setupGuard m o cc label := [Instruction (Cmp m o);Instruction (JumpIf cc label)].
Theorem setup_guard_correct m o cc label d a b take :
  operandValue d (RM m)=Some a -> operandValue d o=Some b ->
  test cc (subFlags a b (sub a b))=take ->
  BranchTriple (setupGuard m o cc label) label take (fun u=>u=d)
    (fun u=>u=setFlags d (subFlags a b (sub a b))).
Proof.
  intros Left Right Test; unfold setupGuard.
  change (BranchTriple ([Instruction (Cmp m o)]++[Instruction (JumpIf cc label)]) label take
    (fun u=>u=d) (fun u=>u=setFlags d (subFlags a b (sub a b)))).
  apply prefix_flags_branch; eapply triple_weaken; [intros u E; exact E| |eapply cmp_operand_correct; eauto].
  intros u ->; split; [reflexivity|exact Test].
Qed.
Theorem setup_guard_pass m o cc label d a b :
  operandValue d (RM m)=Some a -> operandValue d o=Some b ->
  test cc (subFlags a b (sub a b))=false ->
  Triple (setupGuard m o cc label) (fun u=>u=d)
    (fun u=>u=setFlags d (subFlags a b (sub a b))).
Proof. intros L R T; apply (proj1 (branch_not_taken _ label _ _)); eapply setup_guard_correct; eauto. Qed.
Print Assumptions setup_guard_correct.
End AguaLAbiGuard.
