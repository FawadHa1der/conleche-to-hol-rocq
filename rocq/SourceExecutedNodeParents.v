(** The one actually executed root-and-seed forest has its computed
    preorder parent pointers, including repeated identical node syntax. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail NestedPosDeriv
  SourcePosTree SourcePassVisitForest SourceNodeChildren SourceNodeOwners SourceNodeParents.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExecutedNodeParents.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Theorem roots:forall ops q ctx holes trees,SourcePassVisitForest.Execution ops q ctx holes trees->
  Forall(fun t=>SourcePosTree.occurrence t=[])trees.
Proof.
  intros ops q ctx holes trees[roots[seeds[-> [rootRuns seedRuns]]]].
  apply Forall_app;split.
  - induction rootRuns;cbn[concat];[constructor|].
    apply Forall_app;split;[exact(SourceNodeChildren.roots _ _ _ _ _ H)|exact IHrootRuns].
  - induction seedRuns;cbn[concat];[constructor|].
    apply Forall_app;split;[exact(SourceNodeChildren.roots _ _ _ _ _ H)|exact IHseedRuns].
Qed.
Theorem checked:forall ops q ctx holes trees,SourcePassVisitForest.Execution ops q ctx holes trees->
  SourceNodeOwners.ParentPtrs(SourcePosTree.forest trees)(SourceNodeParents.pointers trees).
Proof. intros;eapply SourceNodeParents.checked;exact(roots _ _ _ _ _ H). Qed.
End SourceExecutedNodeParents.
Print Assumptions SourceExecutedNodeParents.checked.
