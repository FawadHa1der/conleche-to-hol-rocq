(** Static structure reconstruction on semantic values. Weak comparisons
    retain the proof-point convention of source definitional equality.
    This law must be constructed with each accepted eta-capable family. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare SpineModel
  SourceProjectionTypes SourceComparisonValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEtaValues.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Definition Holds(env:Env)(cval:Name->(Name->nat)->V):Prop:=forall T former caps c ctor np nf,
  Env_find env T=Some(CIInd former caps)->Env_find env c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->Name_mem T reservedBasisNames=false->Name_mem c reservedBasisNames=false->
  cv_lparams ctor=cv_lparams former->forall phi us vs xs ps major,
  length us=length(cv_lparams ctor)->length vs=length(cv_lparams former)->
  UniverseCompare.isEquivList us vs=Some true->length xs=np+nf->length ps=caps_etaParams caps->
  SpineModel.Slots(SourceProjectionTypes.head cval env phi c us)xs->
  SpineModel.Slots(SourceProjectionTypes.head cval env phi T vs)ps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head cval env phi T vs)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head cval env phi T vs)ps->
  SpineModel.apps(SourceProjectionTypes.head cval env phi c us)xs<>pt->major<>pt->
  Forall2 SourceComparisonValues.WeakEq(firstn(caps_etaParams caps)xs)ps->
  Forall2 SourceComparisonValues.WeakEq(skipn(caps_etaParams caps)xs)
    (map(fun i=>field(S i)major)(seq 0(caps_etaFields caps)))->
  SpineModel.apps(SourceProjectionTypes.head cval env phi c us)xs=major.
Lemma empty:forall cval,Holds Env_empty cval.
Proof. intros cval T former caps c ctor np nf hf;discriminate. Qed.
End Values.
End SourceEtaValues.
Print Assumptions SourceEtaValues.empty.
