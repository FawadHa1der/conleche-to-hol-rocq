(** Finite recursive use of the actual loop backedge. The continuation is
    a proved smaller execution contract; this rule itself is derived from
    the concrete instruction/label semantics in while_iteration. *)
From ConLeche Require Import X64 X64Hoare X64BranchHoare X64JumpHoare X64WhileHoare.
Import X64 X64Hoare X64BranchHoare X64JumpHoare X64WhileHoare.
Set Implicit Arguments.
Module X64WhileRecursion.
Theorem while_repeat_branch condition body fuel head finish target take P Q R T Out :
  BranchTriple condition finish false P Q -> Triple body Q R -> Triple fuel R T ->
  (forall d,T d -> BranchTriple (whileCode condition body fuel head finish) target take (fun u=>u=d) Out) ->
  BranchTriple (whileCode condition body fuel head finish) target take P Out.
Proof.
  intros Cond Body Fuel Again prog host k d K Code Pre Next.
  eapply while_iteration; [exact Code|exact Cond|exact Body|exact Fuel|exact Pre|].
  intros u After; eapply (Again u After); [exact Code|reflexivity|exact Next].
Qed.
Theorem while_repeat_triple condition body fuel head finish P Q R T Out :
  BranchTriple condition finish false P Q -> Triple body Q R -> Triple fuel R T ->
  (forall d,T d -> Triple (whileCode condition body fuel head finish) (fun u=>u=d) Out) ->
  Triple (whileCode condition body fuel head finish) P Out.
Proof.
  intros Cond Body Fuel Again; apply (proj1 (branch_not_taken _ finish _ _)).
  eapply while_repeat_branch; [exact Cond|exact Body|exact Fuel|].
  intros d After; apply (proj2 (branch_not_taken _ finish _ _)); apply Again,After.
Qed.
Print Assumptions while_repeat_branch.
End X64WhileRecursion.
