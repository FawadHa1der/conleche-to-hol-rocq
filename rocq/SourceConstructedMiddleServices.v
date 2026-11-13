(** Persistent old-rule services in the actual constructor model returned
    by the accepted nested pass. No equality to a separately reconstructed
    former model and no final recursor computation law is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot CoreLiterals CoreNative
  NestedConstructorConstruction NestedPassFacts NestedStageReadings NestedBlockUnits
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceInstalledInvariant
  SourceDataInvariant SourceScopes SourceBasisFacts SourcePartialKnot
  EnvironmentGrowth SourceModelExtension TemporarySyntaxScopes TemporaryBasisFacts ConstructorBasisFacts
  NatEquationInvariant NatWfInvariant SourceTablePresence SourceTemporaryData
  SourceProjectionFrames SourceProjectionTypes SourceProjectionFields SourceProjectionInvariant
  BlockProjectionScopes FlatConstructorInstall ResolvedReading SourceRecursorEvidence
  SourceUnitCertificate UnitTypeInvariant NullaryEtaMetadata ConstructorActiveEta SourceActiveEta.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMiddleServices.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)env1).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Local Definition data:=SourceInstalledInvariant.data C M H env old installed.
Local Definition formers:=NestedPassFacts.formers _ _ _ _ _ _ _ source.
Local Definition context:=NestedPassFacts.context _ _ _ _ _ _ _ source.
Local Definition groups:=NestedPassFacts.groups _ _ _ _ _ _ _ source.
Local Definition growth1:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl raw q out result.
Local Definition growth2:=NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result.
Lemma growth:EnvironmentGrowth.Grows env(em_cval old)envC(em_cval middle).
Proof. exact(EnvironmentGrowth.grows_trans growth1 growth2). Qed.
Lemma extension:SourceModelExtension.Holds env(em_cval old)envC(em_cval middle).
Proof. exact(SourceModelExtension.grows _ _ _ _ growth). Qed.
Lemma scoped:SourceScopes.Scoped envC.
Proof.
  eapply ConstructorBasisFacts.scopes;[exact groups|].
  exact(TemporarySyntaxScopes.scopes _ _ _ _ _ _ _ formers(SourceInstalledInvariant.scoped C M H env old installed)).
Qed.
Lemma whole:SourceBasisFacts.Whole envC.
Proof.
  eapply ConstructorBasisFacts.whole;[exact groups|].
  exact(TemporaryBasisFacts.whole _ _ _ _ _ _ _ formers(SourceInstalledInvariant.whole C M H env old installed)).
Qed.
Lemma nat_capability:natLit_wf envC->CoreLiterals.natLitSupported envC=true.
Proof. exact(SourcePartialKnot.nat_capability envC whole). Qed.
Lemma native:forall c,CoreNative.natOpStored envC c=true->CoreNative.natOpStored env c=true.
Proof.
  intros c hc;apply(TemporaryBasisFacts.native _ _ _ _ _ _ _ formers c).
  exact(ConstructorBasisFacts.native env1(passCtors q)(ctxNumParams ctx)c hc).
Qed.
Lemma structural:NatEquationInvariant.Certified envC(em_cval middle).
Proof.
  apply(NatEquationInvariant.conservative env old envC middle growth).
  - intros c hc hs;exact(native c hs).
  - exact(SourceInstalledInvariant.structural C M H env old installed).
Qed.
Lemma wf:NatWfInvariant.Certified envC(em_cval middle).
Proof.
  apply(NatWfInvariant.conservative env old envC middle growth).
  - intros c hc hs;exact(native c hs).
  - exact(SourceInstalledInvariant.wf C M H env old installed).
Qed.
Lemma tables:SourceTablePresence.Holds envC /\ forall n i,Env_findProj envC n i=Env_findProj env n i.
Proof. exact(SourceTemporaryData.tables _ _ _ _ growth(SourceDataInvariant.table_presence _ _ data)). Qed.
Lemma presence:SourceTablePresence.Holds envC.
Proof. exact(proj1 tables). Qed.
Lemma projection_scope:SourceProjectionFrames.Scoped envC.
Proof.
  intros n i entry hf;rewrite(proj2 tables n i)in hf.
  exact(SourceInstalledInvariant.projection_scope C M H env old installed n i entry hf).
Qed.
Lemma projection_names:SourceProjectionInvariant.ConstructorNames envC.
Proof.
  intros n i entry hf;rewrite(proj2 tables n i)in hf.
  apply(ResolvedReading.resolved_extend env envC(SourceModelExtension.lookup _ _ _ _ extension)).
  exact(SourceDataInvariant.projection_constructors _ _ data n i entry hf).
Qed.
Lemma projection_types:SourceProjectionTypes.Holds envC(em_cval middle).
Proof.
  apply(SourceProjectionInvariant.types _ _ _ _ extension).
  - intros n i entry hf;rewrite(proj2 tables n i)in hf;exact hf.
  - exact(SourceDataInvariant.projection_types _ _ data).
Qed.
Lemma projection_fields:SourceProjectionFields.Holds envC(em_cval middle).
Proof.
  apply(SourceProjectionInvariant.fields _ _ _ _ extension).
  - intros n i entry hf;rewrite(proj2 tables n i)in hf;exact hf.
  - exact(SourceDataInvariant.projection_constructors _ _ data).
  - exact(SourceDataInvariant.projection_fields _ _ data).
Qed.
Lemma recursors:SourceRecursorEvidence.Holds envC(em_cval middle).
Proof.
  apply(SourceRecursorEvidence.extend env(em_cval old)envC(em_cval middle)extension
    (SourceInstalledInvariant.recursors C M H env old installed)).
  intros name cv mi rp rules absent found.
  apply(ConstructorBasisFacts.block_back(passCtors q)(ctxNumParams ctx)env1 name(CIRec cv mi rp rules)I)in found.
  rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ formers)in found.
  apply TemporarySyntaxScopes.recursor_back in found;rewrite absent in found;discriminate.
Qed.
Lemma units:SourceUnitCertificate.UnitTypes envC(em_cval middle).
Proof.
  apply(UnitTypeInvariant.grows env1(em_cval first)envC(em_cval middle)growth2).
  - intros n cv caps found;exact(NullaryEtaMetadata.block_back(passCtors q)(ctxNumParams ctx)env1 n cv caps found).
  - exact(NestedBlockUnits.first_installed C M H env old mode fuel sourceNp decl raw q out result shape installed).
Qed.
Lemma eta:SourceActiveEta.Values envC(em_cval middle).
Proof.
  refine(ConstructorActiveEta.values ops env env1(em_cval old)sourceNp decl raw(passShape q)(InductiveBlocks.blockRawRec raw)
    (passFormers q)ctx holes(passCtors q)(passSorts q)shape formers context _ groups middle growth _
    (SourceDataInvariant.table_presence _ _ data)(SourceDataInvariant.eta_targets _ _ data)
    (SourceDataInvariant.eta_values _ _ data)units).
  - apply NestedStageReadings.names_unique.
  - intros m cs selected j cv nf ctorAt.
    exact(proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl raw q out result m cs selected j cv nf ctorAt)).
Qed.
End Constructed.
End SourceConstructedMiddleServices.
Print Assumptions SourceConstructedMiddleServices.eta.
Print Assumptions SourceConstructedMiddleServices.recursors.
