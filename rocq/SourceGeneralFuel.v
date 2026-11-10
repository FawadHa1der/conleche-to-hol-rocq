(** Full declaration/fold fuel refinement, including every recognized
    general inductive stage and the source shapeless failure path. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceInductiveStage SourceCheckDecl SourceDeclarationFuel BlockDriverRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneralFuel.
Import BlockInstallation ResultRefinement.
Module B:=InductiveBlocks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Fuel.
Variables(mode:CheckMode)(f g:nat).
Hypothesis more:f<=g.
Let opsf:=CoreReduction.checkerOps(CoreKnot.pureKnot mode f).
Let opsg:=CoreReduction.checkerOps(CoreKnot.pureKnot mode g).
Lemma inductive:forall env block np,Refines(SourceInductiveStage.inductive opsf env block np)(SourceInductiveStage.inductive opsg env block np).
Proof.
  intros;unfold SourceInductiveStage.inductive;destruct(SourcePins.SourcePins.basisPinHit block);[apply reflexive|].
  apply bind_refines;[apply reflexive|intro];destruct(B.blockParts np block)as[p|].
  - apply BlockDriverRefinement.block,checker_refines,CoreFuelMonotonicity.all_slots;exact more.
  - intros out hr;exfalso;exact(SourceInductiveStage.shapeless_never opsf env block out hr).
Qed.
Theorem declaration:forall pins env d,
  Refines(SourceCheckDecl.check mode opsf pins env d)(SourceCheckDecl.check mode opsg pins env d).
Proof.
  intros pins env d;destruct d;cbn[SourceCheckDecl.check].
  - apply SourceDeclarationFuel.axiom;exact more.
  - apply SourceDeclarationFuel.definition;exact more.
  - apply bind_refines;[apply SourceDeclarationFuel.constant;exact more|intro;apply SourceDeclarationFuel.theorem_value;exact more].
  - apply SourceDeclarationFuel.opaque_value;exact more.
  - apply reflexive.
  - apply inductive.
  - apply reflexive.
Qed.
Theorem fold:forall ds pins env,Refines(SourceCheckDecl.fold mode opsf pins env ds)(SourceCheckDecl.fold mode opsg pins env ds).
Proof. induction ds;intros;cbn[SourceCheckDecl.fold];[apply reflexive|];apply bind_refines;[apply declaration|intro;apply IHds]. Qed.
End Fuel.
End SourceGeneralFuel.
Print Assumptions SourceGeneralFuel.fold.
