(** Error exits retaining exact register frames and unchanged byte memory. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64RegFrame X64BranchHoare X64ExitHoare.
Import X64Words X64 X64Layout X64Hoare X64RegFrame X64BranchHoare X64ExitHoare.
Set Implicit Arguments.
Module X64RegisterExit.
Definition RegExits code target A d := BranchTriple code target true (fun t=>t=d) (fun t=>RegFrame A d t).
Lemma reg_exits_forget code target A d : RegExits code target A d -> Exits code target (fun t=>t=d).
Proof. intro E; eapply branch_weaken; [intros t H; exact H|auto|exact E]. Qed.
Lemma reg_exits_suffix code suffix target A d : RegExits code target A d -> RegExits (code++suffix) target A d.
Proof. intros E p h k t K C H N; eapply E; [eapply segment_app_left; exact C|exact H|exact N]. Qed.
Lemma reg_exits_weaken code target A B d : (forall q,A q -> B q) -> RegExits code target A d -> RegExits code target B d.
Proof. intros Sub E; eapply branch_weaken; [intros t H; exact H|intros t F; eapply rf_weaken; eauto|exact E]. Qed.
Lemma reg_exits_prefix code suffix target A d Q : Triple code (fun t=>t=d) Q ->
  (forall t,Q t -> RegFrame A d t /\ RegExits suffix target A t) -> RegExits (code++suffix) target A d.
Proof.
  intros T Next; eapply triple_branch_bind; [exact T|]. intros t Qt; destruct (Next t Qt) as [F E].
  eapply branch_weaken; [intros u H; exact H| |exact E]. intros u F'.
  eapply rf_weaken with (A:=regUnion A A); [intros q [H|H]; exact H|eapply rf_trans; eauto].
Qed.
Print Assumptions reg_exits_prefix.
End X64RegisterExit.
