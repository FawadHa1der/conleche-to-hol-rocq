(** Error exits with an actual scratch-register/byte-memory frame. Unlike
    Exits, this contract retains the state needed by caller continuations. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64Frames X64BranchHoare X64BranchOwnership X64Ownership X64ExitHoare.
Import X64Words X64 X64Layout X64Hoare X64Frames X64BranchHoare X64BranchOwnership X64Ownership X64ExitHoare.
Set Implicit Arguments.
Module X64FrameExit.
Definition FrameExits code target A d := BranchTriple code target true (fun t=>t=d) (fun t=>Frame A d t).
Lemma frame_exits_forget code target A d : FrameExits code target A d -> Exits code target (fun t=>t=d).
Proof. intro E; eapply branch_weaken; [intros t H; exact H|auto|exact E]. Qed.
Lemma frame_exits_suffix code suffix target A d : FrameExits code target A d -> FrameExits (code++suffix) target A d.
Proof. intros E p h k t K C H N; eapply E; [eapply segment_app_left; exact C|exact H|exact N]. Qed.
Lemma frame_exits_weaken code target A B d : (forall q,A q -> B q) -> FrameExits code target A d -> FrameExits code target B d.
Proof. intros Sub E; eapply branch_weaken; [intros t H; exact H|intros t F; eapply frame_weaken; eauto|exact E]. Qed.
Lemma frame_exits_prefix code suffix target A d Q : Triple code (fun t=>t=d) Q ->
  (forall t,Q t -> Frame A d t /\ FrameExits suffix target A t) -> FrameExits (code++suffix) target A d.
Proof.
  intros T Next; eapply triple_branch_bind; [exact T|]. intros t Qt; destruct (Next t Qt) as [F E].
  eapply branch_weaken; [intros u H; exact H| |exact E]. intros u F'.
  eapply frame_weaken with (A:=union A A); [intros q [H|H]; exact H|eapply frame_trans; eauto].
Qed.
Lemma frame_exits_keeps code target A d : FrameExits code target A d ->
  BranchTriple code target true (fun t=>t=d) (fun t=>Frame A d t /\ Keeps d t).
Proof. intro E; exact (@branch_keeps code target true (fun t=>t=d) (fun t=>Frame A d t) d eq_refl E). Qed.
Print Assumptions frame_exits_prefix.
Print Assumptions frame_exits_keeps.
End X64FrameExit.
