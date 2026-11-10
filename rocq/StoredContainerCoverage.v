(** Model/Inductives/ContSem.lean: exact named coverage for external
    inductive containers. This records the order returned by nestContainer,
    including constructor-free members and their parameter/universe data.
    It is a companion of constructed family presentations; a semantic
    EnvModel alone does not imply this coverage. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module StoredContainerCoverage.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Record BlockOk{V}(env:Env)(ctx:NestCtx)(datum:D.Data V):Prop:={
  names_unique:NoDup(D.names datum);
  all_names:forall m,m<D.members datum->forall cv caps,
    Env_find env(D.member datum m)=Some(CIInd cv caps)->caps_all caps=D.names datum;
  constructors:forall c,c<D.members datum->exists np entries,
    nestContainer ctx(D.member datum c)=Some(np,entries) /\length entries=D.constructorCount datum c /\
    forall j cv nf,nth_error entries j=Some(cv,nf)->
      Env_find env(D.constructorName datum c j)=Some(CICtor cv np nf);
  no_constructors:forall c,c<D.members datum->forall np,
    nestContainer ctx(D.member datum c)=Some(np,[])->exists cv caps,
    Env_find env(D.member datum c)=Some(CIInd cv caps) /\NoDup(cv_lparams cv) /\
    (forall psi,length(D.params datum psi)=np) /\forall m,m<D.members datum->exists cvm capsm,
      Env_find env(D.member datum m)=Some(CIInd cvm capsm) /\cv_lparams cvm=cv_lparams cv
}.
Record Cover{V}(env:Env)(ctx:NestCtx)(blocks:list(D.Data V)):Prop:={
  find_matches:forall n,ctxFind ctx n=Env_find env n;
  external:forall n cv caps,Env_find env n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
    exists datum,In datum blocks /\exists m,m<D.members datum /\D.member datum m=n;
  block_metadata:forall datum,In datum blocks->BlockOk env ctx datum
}.
Section Recorded.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Record Presentations(cval:Name->(Name->nat)->V):Type:={
  blocks:list(D.Data V);
  names_length:forall datum,In datum blocks->length(D.names datum)=D.members datum;
  clauses:forall datum,In datum blocks->D.Clause C M H datum cval
}.
Definition empty(cval:Name->(Name->nat)->V):Presentations cval.
Proof. refine({|blocks:=[]|});intros datum hd;contradiction. Defined.
End Recorded.
Lemma container_find:forall ctx c np entries,nestContainer ctx c=Some(np,entries)->
  exists cv caps,ctxFind ctx c=Some(CIInd cv caps).
Proof.
  intros ctx c np entries hr;unfold nestContainer in hr.
  destruct(ctxFind ctx c)as[ci|]eqn:hf;[destruct ci|];try discriminate;exists val,caps;reflexivity.
Qed.
Lemma contexts:forall ctx ctx',
  (forall n,ctxFind ctx n=ctxFind ctx' n)->forall c,nestContainer ctx c=nestContainer ctx' c.
Proof.
  intros ctx ctx' same c;unfold nestContainer;rewrite same.
  destruct(ctxFind ctx' c)as[ci|];[destruct ci|];try reflexivity.
  assert(hfilter:forall names,
    filterMap(fun n=>optionBind(ctxFind ctx n)(nestCtorEntry c))names=
    filterMap(fun n=>optionBind(ctxFind ctx' n)(nestCtorEntry c))names).
  { intro names;induction names;[reflexivity|cbn[filterMap];rewrite same,IHnames;reflexivity]. }
  rewrite hfilter;reflexivity.
Qed.
Theorem empty_cover:forall V ctx,(forall n,ctxFind ctx n=Env_find Env_empty n)->
  @Cover V Env_empty ctx[].
Proof. intros V ctx hf;constructor;[exact hf|intros n cv caps h;discriminate|intros datum h;contradiction]. Qed.
End StoredContainerCoverage.
Print Assumptions StoredContainerCoverage.empty_cover.
