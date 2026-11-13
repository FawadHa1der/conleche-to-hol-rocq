(** The executed root-and-seed decomposition supplies closure of every
    occurrence stack, including the nonempty occurrence of a cached node. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail NestedPosDeriv
  SourcePosTree SourceNodeScopes SourcePassVisitForest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExecutedNodeScopes.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Theorem checked:forall ops q ctx holes ts,SourcePassVisitForest.Execution ops q ctx holes ts->
  SourceNodeScopes.ForestScoped ctx ts.
Proof.
  intros ops q ctx holes ts[roots[seeds[-> [root_runs seed_runs]]]].
  apply SourceNodeScopes.forest_append.
  - induction root_runs;cbn[concat];[constructor|].
    apply SourceNodeScopes.forest_append;[exact(SourceNodeScopes.derived _ _ _ _ _ H (Forall_nil _))|exact IHroot_runs].
  - induction seed_runs;cbn[concat];[constructor|].
    apply SourceNodeScopes.forest_append;[exact(SourceNodeScopes.derived _ _ _ _ _ H)|exact IHseed_runs].
Qed.
End SourceExecutedNodeScopes.
Print Assumptions SourceExecutedNodeScopes.checked.
