(** The actual source definition/value checks preserve a model that
    discharges every checker capability for ordinary declaration prefixes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot CoreNative SourceKnot SourceValues SourceScopes
  EnvironmentGrowth NatEquationInstall NatEquationInvariant NatWfInvariant NatDefinitionStage NatCertifiedDefinition
  SourceBasisEnvironment SourceBasisKnot SourceOrdinaryShape SourceOrdinaryKnot.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOrdinaryInvariant.
Import BlockInstallation CoreReduction CoreKnot.
Module BE:=SourceBasisEnvironment.
Lemma stored_reflect : forall env ci,const_value ci=None ->forall c,
  CoreNative.natOpStored(mkEnv(ci::env_consts env)(env_tables env))c=true ->CoreNative.natOpStored env c=true.
Proof.
  intros env ci hn c h;unfold CoreNative.natOpStored,Env_find in h;cbn[env_consts find_const]in h.
  destruct(Name_eqb(ci_name ci)c);[destruct ci;discriminate|exact h].
Qed.
Section Invariant.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Holds env(m:EnvModel env):Prop:={
  growth:EnvironmentGrowth.Grows BE.env(em_cval(@BE.model V C M H))env(em_cval m);
  shape:SourceOrdinaryShape.OnlyBasisData env;
  scoped:SourceScopes.Scoped env;
  structural:NatEquationInvariant.Certified env(em_cval m);
  wf:NatWfInvariant.Certified env(em_cval m)
}.
Theorem basis : Holds BE.env(@BE.model V C M H).
Proof.
  constructor;[constructor|exact SourceOrdinaryShape.basis|exact BE.scoped| |];
    intros phi c hc hs;rewrite SourceBasisKnot.native_unavailable in hs;discriminate.
Qed.
Theorem core : forall env(m:EnvModel env),Holds env m ->forall phi fuel mode,
  verifiedChecks mode=true ->SourceKnot.Sound env m phi(pureKnot mode fuel).
Proof.
  intros env m h;exact(@SourceOrdinaryKnot.sound V C M H env m
    (growth env m h)(shape env m h)(scoped env m h)(structural env m h)(wf env m h)).
Qed.
Definition definition : forall env(m:EnvModel env),Holds env m ->forall fuel mode pins cv value hint env',
  verifiedChecks mode=true ->NatDefinitionStage.check(checkerOps(pureKnot mode fuel))pins env cv value hint=ret env' ->
  {out:EnvModel env' & Holds env' out}.
Proof.
  intros env m h fuel mode pins cv value hint env' hv hr.
  set(calls:=fun phi=>core env m h phi fuel mode hv).
  destruct(@NatCertifiedDefinition.install V ST env m(pureKnot mode fuel)calls pins cv value hint env'
    (scoped env m h)(structural env m h)(wf env m h)hr)as[out[hgrowth[hscope[hstruct hwf]]]].
  exists out;constructor.
  - exact(EnvironmentGrowth.grows_trans(growth env m h)hgrowth).
  - destruct(NatDefinitionStage.run(checkerOps(pureKnot mode fuel))pins env cv value hint env' hr)as[_[_[hout _]]].
    rewrite hout;apply SourceOrdinaryShape.cons;[exact(shape env m h)|reflexivity].
  - exact hscope.
  - exact hstruct.
  - exact hwf.
Defined.
Definition other_value : forall env(m:EnvModel env),Holds env m ->forall fuel mode cv value ci,
  verifiedChecks mode=true ->toConstantVal ci=cv ->const_value ci=None ->SourceOrdinaryShape.dataInfo ci=false ->
  checkConstantVal(checkerOps(pureKnot mode fuel))env cv=ret tt ->
  SourceValues.checkValue(checkerOps(pureKnot mode fuel))env cv value=ret tt ->
  {out:EnvModel(mkEnv(ci::env_consts env)(env_tables env)) &
    Holds(mkEnv(ci::env_consts env)(env_tables env))out}.
Proof.
  intros env m h fuel mode cv value ci hv hci hn hd hc hh.
  set(calls:=fun phi=>core env m h phi fuel mode hv).
  assert(hvalue:forall v,const_value ci=Some v ->v=value)by(intros v he;rewrite hn in he;discriminate).
  destruct(@SourceValues.install_growth V ST env m(pureKnot mode fuel)calls cv value ci hci hvalue hc hh)
    as[out[hgrowth hread]].
  exists out;constructor.
  - exact(EnvironmentGrowth.grows_trans(growth env m h)hgrowth).
  - apply SourceOrdinaryShape.cons;[exact(shape env m h)|exact hd].
  - apply SourceScopes.cons;[exact(scoped env m h)|].
    exact(SourceScopes.checked(checkerOps(pureKnot mode fuel))env cv value ci hci hvalue hc hh).
  - eapply NatEquationInvariant.conservative;[exact hgrowth| |exact(structural env m h)].
    intros c hname hs;exact(stored_reflect env ci hn c hs).
  - eapply NatWfInvariant.conservative;[exact hgrowth| |exact(wf env m h)].
    intros c hname hs;exact(stored_reflect env ci hn c hs).
Defined.
End Invariant.
End SourceOrdinaryInvariant.
Print Assumptions SourceOrdinaryInvariant.definition.
Print Assumptions SourceOrdinaryInvariant.other_value.
