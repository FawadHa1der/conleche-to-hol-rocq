(** The executed root-and-seed decomposition supplies closure of every
    occurrence stack, including the nonempty occurrence of a cached node. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail NestedPosDeriv
  SourcePosTree SourceProgressiveNodes SourcePassVisitForest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExecutedProgressiveNodes.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Theorem checked:forall ops q ctx holes ts,SourcePassVisitForest.Execution ops q ctx holes ts->
  SourceProgressiveNodes.Forest ctx ts.
Proof.
  intros ops q ctx holes ts[roots[seeds[-> [root_runs seed_runs]]]].
  apply SourceProgressiveNodes.append.
  - induction root_runs;cbn[concat];[constructor|].
    apply SourceProgressiveNodes.append;[exact(SourceProgressiveNodes.derived _ _ _ _ _ H (SourceProgressiveNodes.empty ctx))|exact IHroot_runs].
  - induction seed_runs;cbn[concat];[constructor|].
    apply SourceProgressiveNodes.append;[exact(SourceProgressiveNodes.derived _ _ _ _ _ H)|exact IHseed_runs].
Qed.
End SourceExecutedProgressiveNodes.
Print Assumptions SourceExecutedProgressiveNodes.checked.
