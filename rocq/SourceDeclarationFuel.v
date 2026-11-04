(** A single finite source fuel can cover all successful declarations in
    a basis-backed stream. This includes native certificate retries and
    deferred theorem proposition checks, and preserves successful results. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot ResultRefinement SourceValues SourceCheckerSplit
  SourceInductiveStage SourceCheckDecl SourceDeclarationAcceptance SourceTrustStage NatOperationInstall NatDefinitionStage
  CachedDeclarationChecks CachedDeclarationSimulation CachedCheckedValues CachedAxiomStage CachedNatEquations
  CachedWfMonotonicity CachedReduceCertificate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeclarationFuel.
Import BlockInstallation ResultRefinement.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Fuel.
Variables(mode:CheckMode)(f g:nat).
Hypothesis more:f<=g.
Let opsf:=CoreReduction.checkerOps(CoreKnot.pureKnot mode f).
Let opsg:=CoreReduction.checkerOps(CoreKnot.pureKnot mode g).
Lemma constant:forall env cv,Refines(checkConstantVal opsf env cv)(checkConstantVal opsg env cv).
Proof. intros;apply CachedCheckedValues.constant_monotone;exact more. Qed.
Lemma value:forall env cv val,Refines(SourceValues.checkValue opsf env cv val)(SourceValues.checkValue opsg env cv val).
Proof. intros;apply CachedCheckedValues.value_monotone;exact more. Qed.
Lemma group:forall env vg,Refines(SourceCheckerSplit.checkValueGroup opsf env vg)(SourceCheckerSplit.checkValueGroup opsg env vg).
Proof.
  intros;unfold opsf,opsg;rewrite !CachedDeclarationChecks.group_reference.
  apply bind_refines;[apply CachedDeclarationSimulation.type_monotone;exact more|intro].
  apply bind_refines;[apply reflexive|intro;apply CachedDeclarationSimulation.value_monotone;exact more].
Qed.
Lemma theorem_value:forall env cv val,Refines(SourceValues.checkThmVal opsf env cv val)(SourceValues.checkThmVal opsg env cv val).
Proof. intros;rewrite !SourceCheckerSplit.theorem_split;apply bind_refines;[apply group|intro;apply reflexive]. Qed.
Lemma definition:forall pins env cv val hint,Refines(NatDefinitionStage.check opsf pins env cv val hint)(NatDefinitionStage.check opsg pins env cv val hint).
Proof.
  intros;unfold NatDefinitionStage.check;apply bind_refines.
  - unfold NatOperationInstall.definitionStage;apply bind_refines;[apply constant|intro].
    apply bind_refines.
    + unfold SourceValues.checkDefnVal;apply bind_refines;[apply value|intro;apply reflexive].
    + intro env2;apply bind_refines;[apply CachedNatEquations.structural_monotone;exact more|intro;apply reflexive].
  - intro env2;apply bind_refines.
    + destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpWfNames);[apply CachedWfMonotonicity.check;exact more|apply reflexive].
    + intro;apply reflexive.
Qed.
Lemma opaque_value:forall env cv val,Refines(SourceTrustStage.opaque opsf env cv val)(SourceTrustStage.opaque opsg env cv val).
Proof.
  intros;unfold SourceTrustStage.opaque;apply bind_refines;[apply constant|intro].
  apply bind_refines.
  - unfold SourceValues.checkOpaqueVal;apply bind_refines;[apply value|intro;apply reflexive].
  - intro env2;apply bind_refines.
    + destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames);[apply CachedReduceCertificate.monotone;exact more|apply reflexive].
    + intro;apply reflexive.
Qed.
Lemma axiom:forall env cv,Refines(SourceCheckDecl.axiom opsf env cv)(SourceCheckDecl.axiom opsg env cv).
Proof.
  intros;rewrite !CachedAxiomStage.source_split;destruct(Name_eqb(cv_name cv)quotSoundName);[apply reflexive|].
  apply bind_refines;[apply constant|intro;apply reflexive].
Qed.
Theorem declaration:forall pins env d,SourceDeclarationAcceptance.Supported d->
  Refines(SourceCheckDecl.check mode opsf pins env d)(SourceCheckDecl.check mode opsg pins env d).
Proof.
  intros pins env d hd;destruct d;cbn[SourceCheckDecl.check].
  - apply axiom.
  - apply definition.
  - apply bind_refines;[apply constant|intro;apply theorem_value].
  - apply opaque_value.
  - apply reflexive.
  - destruct hd as[k hk];unfold SourceInductiveStage.inductive;rewrite hk;apply reflexive.
  - apply reflexive.
Qed.
Theorem fold:forall ds pins env,Forall SourceDeclarationAcceptance.Supported ds->
  Refines(SourceCheckDecl.fold mode opsf pins env ds)(SourceCheckDecl.fold mode opsg pins env ds).
Proof.
  induction ds as[|d ds ih];intros pins env hd;[apply reflexive|].
  inversion hd as[|x xs hd' hds];subst;cbn[SourceCheckDecl.fold];apply bind_refines;
    [apply declaration;exact hd'|intro next;apply ih;exact hds].
Qed.
End Fuel.
End SourceDeclarationFuel.
Print Assumptions SourceDeclarationFuel.fold.
