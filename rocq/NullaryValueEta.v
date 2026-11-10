(** Nullary structure reconstruction follows from the actual stored
    constructor signature and the installed unitlike carrier. This static
    equation is valid for arbitrary graded values and runtime universes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall LevelCompare
  SpineModel SourceProjectionTypes SourceComparisonValues SourceUnitCertificate
  NullaryConstructorValues ValueSpineComparison.
Import ListNotations.
Unset Implicit Arguments.
Module NullaryValueEta.
Import BlockInstallation.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env).
Local Abbreviation cv:=(em_cval model).
Lemma head_levels:forall name ci,Env_find env name=Some ci->forall phi us vs,
  UniverseCompare.isEquivList us vs=Some true->
  SourceProjectionTypes.head cv env phi name us=SourceProjectionTypes.head cv env phi name vs.
Proof.
  intros name ci hf phi us vs he;unfold SourceProjectionTypes.head;cbn[interp];rewrite hf.
  apply(em_cval_congr model);apply UniverseCompare.substFn_eval_congr.
  apply UniverseCompare.isEquivList_sound;exact he.
Qed.
Theorem equation:SourceUnitCertificate.UnitTypes env cv->forall T former caps c ctor np ds,
  Env_find env T=Some(CIInd former caps)->Env_find env c=Some(CICtor ctor np 0)->
  cv_lparams ctor=cv_lparams former->caps_unitlike caps=true->caps_unitParams caps=np->
  Name_mem T reservedBasisNames=false->
  InductiveBlocks.stripPis np(cv_type ctor)=Some(ds,mkAppN(EConst T(map LParam(cv_lparams ctor)))(structPsAt 0 np))->
  forall phi us vs xs ps major,
  length us=length(cv_lparams ctor)->UniverseCompare.isEquivList us vs=Some true->length xs=np->length ps=np->
  SpineModel.Slots(SourceProjectionTypes.head cv env phi c us)xs->
  SpineModel.Slots(SourceProjectionTypes.head cv env phi T vs)ps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head cv env phi T vs)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head cv env phi T vs)ps->
  SpineModel.apps(SourceProjectionTypes.head cv env phi c us)xs<>pt->
  Forall2 SourceComparisonValues.WeakEq xs ps->
  SpineModel.apps(SourceProjectionTypes.head cv env phi c us)xs=major.
Proof.
  intros units T former caps c ctor np ds hT hc hl hu hp hn hsig phi us vs xs ps major
    hus heq hx hps hcs hts ht hm hne he.
  destruct(NullaryConstructorValues.member env model c ctor np T former caps ds hc hT hl hsig phi us xs hus hx hcs hne)
    as[hxs[hTx hmem]].
  assert(hhead:SourceProjectionTypes.head cv env phi T us=SourceProjectionTypes.head cv env phi T vs).
  { exact(head_levels T _ hT phi us vs heq). }
  assert(htypes:SpineModel.apps(SourceProjectionTypes.head cv env phi T us)xs=
    SpineModel.apps(SourceProjectionTypes.head cv env phi T vs)ps).
  { exact(ValueSpineComparison.applications xs ps he _ _ (fun _ _=>hhead)hxs hts(IsTy_ne_pt hTx)(IsTy_ne_pt ht)). }
  rewrite htypes in hmem.
  unfold SourceProjectionTypes.head in ht,hm,hmem;cbn[interp]in ht,hm,hmem;rewrite hT in ht,hm,hmem;cbn[toConstantVal]in ht,hm,hmem.
  exact(units T former caps hT hu hn(Level_substFn phi(cv_lparams former)vs)ps ltac:(rewrite hp;exact hps)ht _ _ hmem hm).
Qed.
End Values.
End NullaryValueEta.
Print Assumptions NullaryValueEta.equation.
