(** Ownership preservation for branch-shaped concrete code contracts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Layout X64BranchHoare X64Ownership.
Import X64 X64Layout X64BranchHoare X64Ownership.
Set Implicit Arguments.
Module X64BranchOwnership.
Theorem branch_keeps code target take P Q d : P d -> BranchTriple code target take P Q ->
  BranchTriple code target take (fun t=>t=d) (fun t=>Q t /\ Keeps d t).
Proof.
  intros Pd T p h k s K C E N; subst s.
  assert (Run : Eventually (hostExecutable h)
    (fun t=>pc t=(if take then labels (hostExecutable h) target else addrOf h (k+List.length code)) /\ Q (machine t))
    (State d (addrOf h k))).
  { eapply T; [exact C|exact Pd|]. intros t H; apply Ev_done; split; [reflexivity|exact H]. }
  apply eventually_keeps in Run; eapply eventually_trans; [exact Run|].
  intros [t pc0] [[Pc Qt] Kt]; cbn [machine pc] in *; subst pc0; apply N; auto.
Qed.
Print Assumptions branch_keeps.
End X64BranchOwnership.
