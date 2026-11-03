(** Actual unconditional jumps, preserving arbitrary data postconditions.
    These rules also retain data facts along unreachable suffixes. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare X64BranchHoare.
Import ListNotations X64 X64Parse X64Layout X64Hoare X64BranchHoare.
Set Implicit Arguments.
Module X64JumpHoare.
Theorem jump_branch target P : BranchTriple [Instruction (Jump target)] target true P P.
Proof.
  intros p h k d K C H Next; eapply ev_instruction; [eapply segment_instruction; exact C|].
  cbn [interp All]; apply Next,H.
Qed.
Theorem branch_taken_suffix code suffix target P Q : BranchTriple code target true P Q ->
  BranchTriple (code++suffix) target true P Q.
Proof. intros B p h k d K C H Next; eapply B; [eapply segment_app_left; exact C|exact H|exact Next]. Qed.
Lemma branch_not_taken code target P Q : BranchTriple code target false P Q <-> Triple code P Q.
Proof. reflexivity. Qed.
Print Assumptions jump_branch.
End X64JumpHoare.
