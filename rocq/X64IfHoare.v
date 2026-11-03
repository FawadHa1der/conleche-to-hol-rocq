(** Exact if/else composition over conditional and unconditional machine
    jumps. Branch bodies may either fall through or leave through an outer
    label, retaining their data postcondition in both cases. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare X64BranchHoare X64JumpHoare X64ShortCircuit.
Import ListNotations X64 X64Parse X64Layout X64Hoare X64BranchHoare X64JumpHoare X64ShortCircuit.
Set Implicit Arguments.
Module X64IfHoare.
Definition ifCode condition yes no alternative finish :=
  condition++yes++[Instruction (Jump finish);Label alternative]++no++[Label finish].
Theorem if_branch condition yes no alternative finish target choose take P Q R :
  BranchTriple condition alternative (negb choose) P Q ->
  BranchTriple (if choose then yes else no) target take Q R ->
  BranchTriple (ifCode condition yes no alternative finish) target take P R.
Proof.
  intros Cond Body p h k d K Code Pre Next; unfold ifCode in Code.
  pose proof (@segment_app_right p k condition _ Code) as AfterCond.
  pose proof (@segment_app_right p (k+List.length condition) yes _ AfterCond) as Middle.
  cbn [List.app] in Middle.
  eapply Cond; [eapply segment_app_left; exact Code|exact Pre|].
  intros dc Qc; destruct choose; cbn [negb] in *.
  - eapply Body; [eapply segment_app_left; exact AfterCond|exact Qc|].
    intros out Rv; destruct take; [apply Next,Rv|].
    eapply ev_instruction; [eapply segment_instruction; exact Middle|].
    cbn [interp All].
    rewrite (@end_label_address p h k (condition++yes++[Instruction (Jump finish);Label alternative]++no) finish).
    + specialize (Next out Rv); cbn [ifCode] in Next; rewrite <-!app_assoc; exact Next.
    + rewrite <-!app_assoc; exact Code.
  - rewrite (segment_label h (segment_tail Middle)).
    pose proof (@branch_append_label no target take finish Q R Body) as Tail.
    eapply Tail; [exact (segment_tail (segment_tail Middle))|exact Qc|].
    intros out Rv; specialize (Next out Rv); destruct take; [exact Next|].
    unfold ifCode in Next; rewrite !List.length_app in Next; cbn [List.length] in Next.
    rewrite List.length_app; cbn [List.length].
    replace (Datatypes.S (Datatypes.S (k+List.length condition+List.length yes))+(List.length no+1))%nat with
      (k+(List.length condition+(List.length yes+(2+(List.length no+1)))))%nat by lia.
    exact Next.
Qed.
Theorem if_triple condition yes no alternative finish choose P Q R :
  BranchTriple condition alternative (negb choose) P Q ->
  Triple (if choose then yes else no) Q R -> Triple (ifCode condition yes no alternative finish) P R.
Proof. intros C B; apply (proj1 (branch_not_taken _ finish _ _)); eapply if_branch; [exact C|exact B]. Qed.
Print Assumptions if_branch.
End X64IfHoare.
