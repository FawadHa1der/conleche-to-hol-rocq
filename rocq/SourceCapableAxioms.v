(** The exact axiom dispatcher preserves the stored family presentations and typed signatures,
    including its quotient-sound and sorryAx arms that retain the old state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceCheckDecl SourceInductiveStage SourceCanon
  CachedAxiomStage CachedImmediateGeometry SourceModelExtension SourceFoundationAxiomsGrowth
  SourceStoredFoundation SourceSignedFoundation SourceSignedOrdinary.
From ConLeche Require Import SourceCapableFoundation SourceCapableOrdinary.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCapableAxioms.
Import BlockInstallation CoreReduction CoreKnot.
Lemma shape:forall ops env header next,SourceCheckDecl.axiom ops env header=ret next->
  next=env \/next=mkEnv(CIAxiom header::env_consts env)(env_tables env).
Proof.
  intros ops env header next run;rewrite CachedAxiomStage.source_split in run.
  destruct(Name_eqb(cv_name header)quotSoundName).
  - unfold SourceInductiveStage.quotientSound in run;destruct(SourceCanon.infoEqFast _ _)in run;
      [inversion run;left;reflexivity|discriminate].
  - apply bind_ok in run as[[][hc hr]];exact(CachedImmediateGeometry.axiom_tail _ _ _ hr).
Qed.
Section Axioms.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem step:forall env(model:EnvModel env)header next,SourceCapableFoundation.State C M H env model->
  SourceCheckDecl.axiom ops env header=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof.
  intros env model header next old run.
  destruct(shape ops env header next run)as[hs|hs].
  - subst next;exists model;constructor;exact old.
  - destruct(SourceFoundationAxiomsGrowth.step C M H fuel mode verified env model header next
      (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model old)))run)as[nextModel[foundation growth]].
    subst next;exists nextModel;constructor.
    exact(SourceCapableOrdinary.cons C M H env model(CIAxiom header)nextModel old foundation
      (SourceModelExtension.grows _ _ _ _ growth)eq_refl).
Qed.
End Axioms.
End SourceCapableAxioms.
Print Assumptions SourceCapableAxioms.step.
