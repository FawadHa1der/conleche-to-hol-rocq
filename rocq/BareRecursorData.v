(** Existing data services, including the active eta guard, survive the
    temporary empty-rule recursor batch. No new family or projection table
    is introduced, and lookup/value preservation comes from actual model
    growth. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Semantics BlockInstall BlockParts BlockPositivity BlockRecursor BlockRecCheck
  SourceModelExtension EnvironmentGrowth BareRecursorFacts SourceProjectionFrames
  SourceTablePresence SourceProjectionTypes SourceProjectionFields SourceProjectionInvariant
  SourceActiveEta UnitTypeInvariant SourceUnitCertificate MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module BareRecursorData.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Section Services.
Context{V:Type}{ST:SetTheory V}.
Lemma growth_tables:forall(old:Env)(value:Name->(Name->nat)->V)(fresh:Env)(value':Name->(Name->nat)->V),
  EnvironmentGrowth.Grows old value fresh value'->SourceTablePresence.Holds old->
  SourceTablePresence.Holds fresh /\ forall n i,Env_findProj fresh n i=Env_findProj old n i.
Proof.
  intros old value fresh value' hg;induction hg;intro hp.
  - split;[exact hp|reflexivity].
  - destruct(IHhg hp)as[hp' he];split.
    + exact(SourceTablePresence.cons env ci hp' H).
    + intros n i;rewrite(SourceTablePresence.projections_cons env ci hp' H);apply he.
Qed.
Variables(env:Env)(cval:Name->(Name->nat)->V)(p:InductiveBlocks.BlockShape)
  (ms:list TargetMajor)(cvs:list ConstantVal)(classes:list nat)(nextval:Name->(Name->nat)->V).
Local Abbreviation next:=(classFeR p ms cvs classes env).
Hypothesis growth:EnvironmentGrowth.Grows env cval next nextval.
Hypothesis presence:SourceTablePresence.Holds env.
Local Definition extension:=SourceModelExtension.grows _ _ _ _ growth.
Lemma tables:forall n i,Env_findProj next n i=Env_findProj env n i.
Proof. exact(proj2(growth_tables _ _ _ _ growth presence)). Qed.
Theorem scopes:SourceProjectionFrames.Scoped env->SourceProjectionFrames.Scoped next.
Proof. intros hs n i entry hf;rewrite tables in hf;exact(hs n i entry hf). Qed.
Theorem types:SourceProjectionTypes.Holds env cval->SourceProjectionTypes.Holds next nextval.
Proof. apply(SourceProjectionInvariant.types _ _ _ _ extension);intros n i entry hf;rewrite tables in hf;exact hf. Qed.
Theorem fields:SourceProjectionInvariant.ConstructorNames env->SourceProjectionFields.Holds env cval->
  SourceProjectionFields.Holds next nextval.
Proof. apply(SourceProjectionInvariant.fields _ _ _ _ extension);intros n i entry hf;rewrite tables in hf;exact hf. Qed.
Theorem units:SourceUnitCertificate.UnitTypes env cval->SourceUnitCertificate.UnitTypes next nextval.
Proof.
  apply(UnitTypeInvariant.grows _ _ _ _ growth);intros n cv caps hf.
  exact(BareRecursorFacts.class_data p ms cvs classes env n(CIInd cv caps)hf I).
Qed.
Theorem eta:SourceActiveEta.Values env cval->SourceActiveEta.Values next nextval.
Proof.
  intros old T former caps c ctor np nf hf hc heta hname hn hn' hl hslots phi us vs xs ps major
    hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields.
  pose proof(BareRecursorFacts.class_data p ms cvs classes env T(CIInd former caps)hf I)as hf0.
  pose proof(BareRecursorFacts.class_data p ms cvs classes env c(CICtor ctor np nf)hc I)as hc0.
  assert(hslots0:MajorPreparation.towerSlotsAll env T(caps_etaFields caps)=true).
  { unfold MajorPreparation.towerSlotsAll in *;apply forallb_forall;intros i hi.
    pose proof(proj1(forallb_forall _ _)hslots i hi)as hs.
    change(isSome(Env_findProj next T i)=true)in hs;rewrite tables in hs;exact hs. }
  rewrite(SourceProjectionInvariant.head _ _ _ _ extension c _ hc0)in hcs,hne|-*.
  rewrite(SourceProjectionInvariant.head _ _ _ _ extension T _ hf0)in hts,ht,hm.
  exact(old T former caps c ctor np nf hf0 hc0 heta hname hn hn' hl hslots0 phi us vs xs ps major
    hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields).
Qed.
End Services.
End BareRecursorData.
Print Assumptions BareRecursorData.eta.
