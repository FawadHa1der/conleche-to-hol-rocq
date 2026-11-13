(** The exact executed root-and-seed decomposition supplies every node's
    frame run, including occurrences restored from the cached root. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail NestedPosDeriv
  SourcePosTree SourceNodeRuns SourcePassVisitForest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceExecutedNodeRuns.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Theorem checked:forall ops q ctx holes ts,SourcePassVisitForest.Execution ops q ctx holes ts->
  SourceNodeRuns.Forest ops(passEnv q)ctx ts.
Proof.
  intros ops q ctx holes ts[roots[seeds[-> [root_runs seed_runs]]]].
  apply SourceNodeRuns.append.
  - induction root_runs;cbn[concat];[constructor|].
    apply SourceNodeRuns.append;[exact(SourceNodeRuns.derived _ _ _ _ _ H)|exact IHroot_runs].
  - induction seed_runs;cbn[concat];[constructor|].
    apply SourceNodeRuns.append;[exact(SourceNodeRuns.derived _ _ _ _ _ H)|exact IHseed_runs].
Qed.
End SourceExecutedNodeRuns.
Print Assumptions SourceExecutedNodeRuns.checked.
