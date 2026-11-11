(** The actual installed False and Empty values satisfy the concrete
    constructor-free stored LFP clauses. Their precise nestContainer
    metadata, including the empty-constructor universe convention, follows
    from the pinned basis declarations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity StoredLfpDatum StoredZeroFamily StoredContainerCoverage
  SourceBasisEnvironment.
Import ListNotations.
Unset Implicit Arguments.
Module SourceZeroPresentations.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Section Presentations.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma primitive_empty:empty=P.empty C M.
Proof.
  apply(P.ext H);intro x;split;intro hx;exfalso;
    [exact(@not_mem_empty V ST x hx)|exact(P.not_mem_empty M H x hx)].
Qed.
Theorem false_clause:forall env(model:EnvModel env),Env_find env falseName=Some BasisSyntax.falseRaw->
  D.Clause C M H(StoredZeroFamily.datum C M falseName 0)(em_cval model).
Proof.
  intros env model hf;apply(StoredZeroFamily.clause C M H falseName 0);intro psi.
  rewrite(@em_false_empty V ST env model BasisSyntax.falseRaw psi hf);apply primitive_empty.
Qed.
Theorem empty_clause:forall env(model:EnvModel env),Env_find env emptyName=Some BasisSyntax.emptyRaw->
  D.Clause C M H(StoredZeroFamily.datum C M emptyName 1)(em_cval model).
Proof.
  intros env model hf;apply(StoredZeroFamily.clause C M H emptyName 1);intro psi.
  rewrite(@em_empty_empty V ST env model BasisSyntax.emptyRaw psi hf);apply primitive_empty.
Qed.
Lemma metadata:forall env ctx name level cv caps,
  (forall n,ctxFind ctx n=Env_find env n)->Env_find env name=Some(CIInd cv caps)->
  caps_all caps=[name]->caps_ctors caps=[]->caps_nparams caps=0->cv_lparams cv=[]->
  StoredContainerCoverage.BlockOk env ctx(StoredZeroFamily.datum C M name level).
Proof.
  intros env ctx name level cv caps find lookup allnames ctors np levels.
  assert(container:nestContainer ctx name=Some(0,[])).
  { unfold nestContainer;rewrite find,lookup,ctors;cbn[filterMap];rewrite np;reflexivity. }
  constructor.
  - constructor;[intro hn;contradiction|constructor].
  - intros m hm cv' caps' hf;assert(m=0)by(cbn[D.members StoredZeroFamily.datum]in hm;lia);subst m.
    change(Env_find env name=Some(CIInd cv' caps'))in hf;rewrite lookup in hf;inversion hf;subst cv' caps';exact allnames.
  - intros c hc;assert(c=0)by(cbn[D.members StoredZeroFamily.datum]in hc;lia);subst c.
    exists 0,[];split;[exact container|split;[reflexivity|intros j ctor nf hj;destruct j;discriminate]].
  - intros c hc count hr;assert(c=0)by(cbn[D.members StoredZeroFamily.datum]in hc;lia);subst c.
    change(nestContainer ctx name=Some(count,[]))in hr;rewrite container in hr;inversion hr;subst count.
    exists cv,caps;split;[exact lookup|split;[rewrite levels;constructor|split;[intros;reflexivity|]]].
    intros m hm;assert(m=0)by(cbn[D.members StoredZeroFamily.datum]in hm;lia);subst m.
    exists cv,caps;split;[exact lookup|reflexivity].
Qed.
Theorem false_metadata:forall env ctx,(forall n,ctxFind ctx n=Env_find env n)->
  Env_find env falseName=Some BasisSyntax.falseRaw->
  StoredContainerCoverage.BlockOk env ctx(StoredZeroFamily.datum C M falseName 0).
Proof. intros env ctx find lookup;eapply metadata;[exact find|exact lookup|reflexivity|reflexivity|reflexivity|reflexivity]. Qed.
Theorem empty_metadata:forall env ctx,(forall n,ctxFind ctx n=Env_find env n)->
  Env_find env emptyName=Some BasisSyntax.emptyRaw->
  StoredContainerCoverage.BlockOk env ctx(StoredZeroFamily.datum C M emptyName 1).
Proof. intros env ctx find lookup;eapply metadata;[exact find|exact lookup|reflexivity|reflexivity|reflexivity|reflexivity]. Qed.
End Presentations.
End SourceZeroPresentations.
Print Assumptions SourceZeroPresentations.false_clause.
Print Assumptions SourceZeroPresentations.empty_clause.
