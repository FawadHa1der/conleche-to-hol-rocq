(** A non-returning code path reaches an actual executable label. The
    suffix rule does not execute unreachable instructions. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Layout X64Hoare X64BranchHoare.
Import X64 X64Layout X64Hoare X64BranchHoare.
Set Implicit Arguments.
Module X64ExitHoare.
Definition Exits code target P := BranchTriple code target true P (fun _=>True).
Lemma exits_suffix code suffix target P : Exits code target P -> Exits (code++suffix) target P.
Proof. intros E p h k d K C H N; eapply E; [eapply segment_app_left; exact C|exact H|exact N]. Qed.
Lemma exits_prefix code suffix target P Q : Triple code P Q ->
  (forall d,Q d -> Exits suffix target (fun t=>t=d)) -> Exits (code++suffix) target P.
Proof. apply triple_branch_bind. Qed.
Lemma exits_pre code target P P' : (forall d,P' d -> P d) -> Exits code target P -> Exits code target P'.
Proof. intros H E; eapply branch_weaken; [exact H|auto|exact E]. Qed.
Print Assumptions exits_suffix.
End X64ExitHoare.
