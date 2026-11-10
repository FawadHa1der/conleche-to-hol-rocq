(** Whole-block successful runs refine when the actual core operations
    refine. This joins independently obtained finite cached witnesses. *)
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  ResultRefinement BlockStageRefinement BlockClassRefinement BlockPositivityRefinement BlockGeneratedRefinement.
Unset Implicit Arguments.
Module BlockDriverRefinement.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall ResultRefinement.
Section Operations.
Variables(o o':CheckerOps).
Hypothesis ops:OpsRefines o o'.
Theorem pass:forall env p rec,Refines(checkBlockPass o env p rec)(checkBlockPass o' env p rec).
Proof.
  intros;unfold checkBlockPass.
  apply bind_refines;[apply BlockStageRefinement.formers;exact ops|intros[env1[cvs p1]]].
  apply bind_refines;[apply BlockStageRefinement.block;exact ops|intros[css sorts]].
  apply bind_refines;[apply reflexive|intros[ctx holes]].
  apply bind_refines;[apply BlockClassRefinement.classes;exact ops|intros[rd ms]].
  apply bind_refines;[apply BlockPositivityRefinement.block;exact ops|intros[kinds[nfs st]]].
  apply bind_refines;[apply BlockPositivityRefinement.seeds;exact ops|intro;apply reflexive].
Qed.
Theorem tail:forall block q,Refines(checkBlockTail o block q)(checkBlockTail o' block q).
Proof.
  intros;unfold checkBlockTail.
  apply bind_refines;[apply BlockStageRefinement.indices;exact ops|intro].
  apply bind_refines;[apply BlockGeneratedRefinement.generated;exact ops|intro;apply reflexive].
Qed.
Theorem block:forall env cs p,Refines(checkBlock o env cs p)(checkBlock o' env cs p).
Proof. intros;unfold checkBlock;apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply pass|intro;apply tail]. Qed.
End Operations.
End BlockDriverRefinement.
Print Assumptions BlockDriverRefinement.block.
