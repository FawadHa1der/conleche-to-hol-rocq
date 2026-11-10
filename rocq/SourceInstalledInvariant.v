(** General persistent source foundation. Its data fields cover actual
    projection, eta, unitlike and recursor behavior; arbitrary installed
    families and nonempty projection tables are permitted. Every general
    block installer must construct these fields, not merely an EnvModel. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge ProjectionPoint Syntax Denotes Semantics EnvExtend
  BlockInstall BlockProjectionScopes SourceProjectionFrames FlatConstructorInstall CoreReduction CoreKnot SourceKnot
  SourceScopes SourceBasisEnvironment SourceBasisFacts SourceBasisStage SourceBasisPreservation
  SourcePartialInvariant SourcePartialKnot SourceOrdinaryShape NatEquationInvariant NatWfInvariant
  CachedStoredFrames CachedIotaFrames CachedPartialScopes
  SourceDataInvariant SourceTablePresence SourceRecursorEvidence SourceBasisRecursorEvidence SourceInstalledKnot UnitTypeInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstalledInvariant.
Import BlockInstallation CoreReduction CoreKnot.
Module D:=SourceDataInvariant.
Module P0:=SourcePartialInvariant.
Module BE:=SourceBasisEnvironment.
Section Invariant.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Holds(env:Env)(model:EnvModel env):Prop:={
  whole:SourceBasisFacts.Whole env;
  dependency:SourceBasisFacts.Loaded env BasisQuot->SourceBasisFacts.Loaded env BasisEq;
  agreement:P0.Agreement C M H env(em_cval model);
  scoped:SourceScopes.Scoped env;
  table_scope:BlockProjectionScopes.Scoped env;
  rules:CachedStoredFrames.RulesScope env;
  rhs:CachedIotaFrames.RhsScope env;
  structural:NatEquationInvariant.Certified env(em_cval model);
  wf:NatWfInvariant.Certified env(em_cval model);
  data:D.Holds env(em_cval model);
  recursors:SourceRecursorEvidence.Holds env(em_cval model)
}.
Lemma projection_scope:forall env model,Holds env model->SourceProjectionFrames.Scoped env.
Proof.
  intros env model h n i entry hf;destruct(BlockProjectionScopes.projection env(table_scope env model h)n i entry hf)as[hc[hu hb]].
  split;[exact hc|exact(FlatConstructorInstallation.bvarBound_guard _ _ hb)].
Qed.
Theorem core:forall env model,Holds env model->forall phi fuel mode,verifiedChecks mode=true->
  SourceKnot.Sound env model phi(pureKnot mode fuel).
Proof.
  intros env model h phi fuel mode verified;apply(@SourceInstalledKnot.sound V ST(@from_core V C M H)env model phi).
  - exact(scoped env model h).
  - exact(structural env model h).
  - exact(wf env model h).
  - exact(SourcePartialKnot.nat_capability env(whole env model h)).
  - exact(projection_scope env model h).
  - exact(D.projection_types _ _ (data env model h)).
  - exact(D.projection_fields _ _ (data env model h)).
  - exact(D.eta_values _ _ (data env model h)).
  - exact(SourceRecursorEvidence.reduction env model(recursors env model h)phi).
  - exact(D.unit_types _ _ (data env model h)).
  - exact verified.
Qed.
Theorem from_partial:forall env model,P0.Holds C M H env model->Holds env model.
Proof.
  intros env model h;constructor.
  - exact(P0.whole C M H env model h).
  - exact(P0.dependency C M H env model h).
  - exact(P0.agreement C M H env model h).
  - exact(P0.scoped C M H env model h).
  - intros tbl ht;rewrite(P0.tables C M H env model h)in ht;contradiction.
  - exact(CachedPartialScopes.rules env(P0.shape C M H env model h)).
  - exact(CachedPartialScopes.rhs env(P0.shape C M H env model h)).
  - exact(P0.structural C M H env model h).
  - exact(P0.wf C M H env model h).
  - constructor.
    + apply SourceTablePresence.none;exact(P0.tables C M H env model h).
    + intros n i entry hf;unfold Env_findProj,Env_findTable in hf;rewrite(P0.tables C M H env model h)in hf;destruct(Env_find env n);discriminate.
    + intros n i entry hf;unfold Env_findProj,Env_findTable in hf;rewrite(P0.tables C M H env model h)in hf;destruct(Env_find env n);discriminate.
    + intros n i entry hf;unfold Env_findProj,Env_findTable in hf;rewrite(P0.tables C M H env model h)in hf;destruct(Env_find env n);discriminate.
    + intros n former caps hf heta hn;rewrite(SourceOrdinaryShape.inductives_reserved env(P0.shape C M H env model h)n former caps hf)in hn;discriminate.
    + intros n former caps c ctor np nf hf hc heta hname hn;
        rewrite(SourceOrdinaryShape.inductives_reserved env(P0.shape C M H env model h)n former caps hf)in hn;discriminate.
    + apply UnitTypeInvariant.basis_backed;exact(P0.shape C M H env model h).
  - intros n cv mi rp rules hf;apply(SourceBasisRecursorEvidence.entry C M H env(em_cval model)
      (P0.whole C M H env model h)(P0.dependency C M H env model h)(P0.agreement C M H env model h)n cv mi rp rules hf).
    exact(P0.shape C M H env model h n _ hf eq_refl).
Qed.
Theorem empty:Holds Env_empty(@EnvModel_empty V ST).
Proof. apply from_partial;exact(P0.empty C M H). Qed.
End Invariant.
End SourceInstalledInvariant.
Print Assumptions SourceInstalledInvariant.core.
Print Assumptions SourceInstalledInvariant.empty.
