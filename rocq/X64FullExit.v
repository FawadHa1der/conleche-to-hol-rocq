(** Exit contracts for mixed optimized-register and stack-temporary paths. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64Frames X64RegFrame X64FullFrame
  X64BranchHoare X64BranchOwnership X64Ownership X64FrameExit X64RegisterExit.
Import X64Words X64 X64Layout X64Hoare X64Frames X64RegFrame X64FullFrame
  X64BranchHoare X64BranchOwnership X64Ownership X64FrameExit X64RegisterExit.
Set Implicit Arguments.
Module X64FullExit.
Definition FullExits code target A B d := BranchTriple code target true (fun t=>t=d) (fun t=>FullFrame A B d t).
Lemma full_exits_suffix code suffix target A B d : FullExits code target A B d -> FullExits (code++suffix) target A B d.
Proof. intros E p h k t K C H N; eapply E; [eapply segment_app_left; exact C|exact H|exact N]. Qed.
Lemma full_exits_weaken code target A B A' B' d : (forall q,A q -> A' q) -> (forall q,B q -> B' q) ->
  FullExits code target A B d -> FullExits code target A' B' d.
Proof. intros RA MB E; eapply branch_weaken; [intros t H; exact H|intros t F; eapply full_weaken; eauto|exact E]. Qed.
Lemma full_exits_prefix code suffix target A B d Q : Triple code (fun t=>t=d) Q ->
  (forall t,Q t -> FullFrame A B d t /\ FullExits suffix target A B t) -> FullExits (code++suffix) target A B d.
Proof.
  intros T Next; eapply triple_branch_bind; [exact T|]. intros t Qt; destruct (Next t Qt) as [F E].
  eapply branch_weaken; [intros u H; exact H| |exact E]. intros u F'; eapply full_trans_same; eauto.
Qed.
Lemma full_exits_register code target A B d : RegExits code target A d -> FullExits code target A B d.
Proof. intro E; eapply branch_weaken; [intros u H; exact H|intros u F; apply full_from_register,F|exact E]. Qed.
Lemma full_exits_memory code target A B d : (forall q,scratch q -> A q) -> FrameExits code target B d -> FullExits code target A B d.
Proof. intros Scratch E; eapply branch_weaken; [intros u H; exact H|intros u F; apply full_from_memory; [exact Scratch|exact F]|exact E]. Qed.
Lemma full_exits_keeps code target A B d : FullExits code target A B d ->
  BranchTriple code target true (fun t=>t=d) (fun t=>FullFrame A B d t /\ Keeps d t).
Proof. intro E; exact (@branch_keeps code target true (fun t=>t=d) (fun t=>FullFrame A B d t) d eq_refl E). Qed.
Print Assumptions full_exits_prefix.
End X64FullExit.
