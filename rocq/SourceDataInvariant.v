(** Persistent semantic services of installed inductive data. There is no
    basis-only shape or empty-table restriction. New family/table installs
    must construct the appropriate value invariants explicitly. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend BlockInstall
  ResolvedReading EnvironmentGrowth SourceModelExtension SourceProjectionTypes SourceProjectionFields SourceProjectionInvariant
  SourceEtaValues SourceEtaInvariant SourceUnitCertificate UnitTypeInvariant SourceTablePresence.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDataInvariant.
Import BlockInstallation.
Definition NoNewFamily ci:=match ci with CIInd cv _=>Name_mem(cv_name cv)reservedBasisNames=true|_=>True end.
Section Invariant.
Context{V:Type}{ST:SetTheory V}.
Record Holds(env:Env)(cval:Name->(Name->nat)->V):Prop:={
  table_presence:SourceTablePresence.Holds env;
  projection_constructors:SourceProjectionInvariant.ConstructorNames env;
  projection_types:SourceProjectionTypes.Holds env cval;
  projection_fields:SourceProjectionFields.Holds env cval;
  eta_targets:SourceEtaInvariant.Targets env;
  eta_values:SourceEtaValues.Holds env cval;
  unit_types:SourceUnitCertificate.UnitTypes env cval
}.
Lemma empty:forall cval,Holds Env_empty cval.
Proof.
  intro cval;constructor;[apply SourceTablePresence.empty|intros n i entry hf;discriminate|
    apply SourceProjectionTypes.empty|apply SourceProjectionFields.empty|apply SourceEtaInvariant.empty|
    apply SourceEtaValues.empty|apply UnitTypeInvariant.empty].
Qed.
Theorem cons_existing:forall env cval ci value,Env_find env(ci_name ci)=None->NoNewFamily ci->Holds env cval->
  Holds(mkEnv(ci::env_consts env)(env_tables env))(extend_cval cval(ci_name ci)value).
Proof.
  intros env cval ci value fresh noNew old.
  pose proof(SourceModelExtension.fresh env cval ci value fresh)as hext.
  assert(hback:SourceProjectionInvariant.Back env(mkEnv(ci::env_consts env)(env_tables env))).
  { intros n i entry hf;rewrite(SourceTablePresence.projections_cons env ci(table_presence env cval old)fresh)in hf;exact hf. }
  assert(former_back:forall n former caps,Env_find(mkEnv(ci::env_consts env)(env_tables env))n=Some(CIInd former caps)->
    Name_mem n reservedBasisNames=false->Env_find env n=Some(CIInd former caps)).
  { intros n former caps hf hres;destruct(Env_find_prepend_inv env ci _ n hf)as[[hn hc]|[hn hc]];[subst ci;subst n;change(Name_mem(cv_name former)reservedBasisNames=false)in hres;unfold NoNewFamily in noNew;rewrite noNew in hres;discriminate|exact hc]. }
  constructor.
  - exact(SourceTablePresence.cons env ci(table_presence env cval old)fresh).
  - intros n i entry hf;unfold resolved.
    destruct(ResolvedReading.resolved_find env _ (projection_constructors env cval old n i entry(hback n i entry hf)))as[ctor hc].
    rewrite(SourceModelExtension.lookup _ _ _ _ hext _ _ hc);reflexivity.
  - exact(SourceProjectionInvariant.types env cval _ _ hext hback(projection_types env cval old)).
  - exact(SourceProjectionInvariant.fields env cval _ _ hext hback(projection_constructors env cval old)(projection_fields env cval old)).
  - intros n former caps hf heta hn;destruct(eta_targets env cval old n former caps(former_back n former caps hf hn)heta hn)as[ctor[np[nf hc]]].
    exists ctor,np,nf;exact(SourceModelExtension.lookup _ _ _ _ hext _ _ hc).
  - eapply SourceEtaInvariant.transfer;[exact hext| |exact(eta_targets env cval old)|exact(eta_values env cval old)].
    intros n former caps hf heta hn;exact(former_back n former caps hf hn).
  - intros n former caps hf hu hn phi args hlen htype x y hx hy.
    pose proof(former_back n former caps hf hn)as hold.
    pose proof(SourceModelExtension.leaf _ _ _ _ hext n _ hold phi)as he;
      rewrite he in htype,hx,hy;exact(unit_types env cval old n former caps hold hu hn phi args hlen htype x y hx hy).
Qed.
Theorem cons:forall env cval ci value,Env_find env(ci_name ci)=None->UnitTypeInvariant.NotFormer ci->Holds env cval->
  Holds(mkEnv(ci::env_consts env)(env_tables env))(extend_cval cval(ci_name ci)value).
Proof. intros env cval ci value hf hn old;apply cons_existing;[exact hf|destruct ci;try exact I;contradiction|exact old]. Qed.
Theorem reserved:forall env cval ci value,Env_find env(ci_name ci)=None->Name_mem(ci_name ci)reservedBasisNames=true->Holds env cval->
  Holds(mkEnv(ci::env_consts env)(env_tables env))(extend_cval cval(ci_name ci)value).
Proof. intros env cval ci value hf hn old;apply cons_existing;[exact hf|destruct ci;try exact I;exact hn|exact old]. Qed.
Theorem grows_existing:forall env cval next nextval,EnvironmentGrowth.Grows env cval next nextval->
  (forall n ci,Env_find next n=Some ci->Env_find env n=None->NoNewFamily ci)->Holds env cval->Holds next nextval.
Proof.
  intros env cval next nextval hg;induction hg;intros allowed old;[exact old|].
  assert(fresh0:Env_find env0(ci_name ci)=None).
  { destruct(Env_find env0(ci_name ci))as[found|]eqn:he;[|reflexivity].
    pose proof(proj1(EnvironmentGrowth.grows_find_value hg _ he))as hh;rewrite H in hh;discriminate. }
  apply cons_existing;[exact H|exact(allowed _ ci(Env_find_prepend_same env ci)fresh0)|].
  apply IHhg;[|exact old];intros n found hf hn;apply(allowed n found);[exact(proj2(Env_find_prepend_other H hf))|exact hn].
Qed.
End Invariant.
End SourceDataInvariant.
Print Assumptions SourceDataInvariant.cons.
