(** The constructed source checker model starts at the empty environment.
    Basis packages and ordinary values can be interleaved; no complete
    preloaded basis or checker-semantic oracle is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot CoreNative SourceKnot SourceValues SourceScopes
  EnvironmentGrowth NatEquationInstall NatEquationInvariant NatWfInvariant NatDefinitionStage NatCertifiedDefinition
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceBasisPreservation
  SourceOrdinaryShape SourceOrdinaryInvariant SourcePartialKnot.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePartialInvariant.
Import BlockInstallation CoreReduction CoreKnot.
Module BS:=SourceBasisStage.
Module BF:=SourceBasisFacts.
Module BP:=SourceBasisPreservation.
Module BE:=SourceBasisEnvironment.
Lemma basis_stored_reflect : forall env kind c,
  CoreNative.natOpStored(BS.installed env(BS.declarations kind))c=true ->CoreNative.natOpStored env c=true.
Proof.
  intros env kind c h;unfold CoreNative.natOpStored in *.
  destruct(Env_find(BS.installed env(BS.declarations kind))c)as[ci|]eqn:hf;[destruct ci|];try discriminate.
  destruct(BP.installed_inv _ env c _ hf)as[hi|hold];[|rewrite hold;reflexivity].
  destruct kind;cbn[BS.declarations BS.B.natBasis]in hi;
    repeat(destruct hi as[hi|hi];[discriminate|]);contradiction.
Qed.
Section Invariant.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition Agreement env(cv:Name->(Name->nat)->V):=forall c ci,
  Env_find env c=Some ci ->Env_find BE.env c=Some ci ->forall phi,
  cv c phi=em_cval(@BE.model V C M H)c phi.
Record Holds env(m:EnvModel env):Prop:={
  whole:BF.Whole env;
  dependency:BF.Loaded env BasisQuot ->BF.Loaded env BasisEq;
  agreement:Agreement env(em_cval m);
  tables:env_tables env=[];
  shape:SourceOrdinaryShape.OnlyBasisData env;
  scoped:SourceScopes.Scoped env;
  structural:NatEquationInvariant.Certified env(em_cval m);
  wf:NatWfInvariant.Certified env(em_cval m)
}.
Theorem empty : Holds Env_empty(@EnvModel_empty V ST).
Proof.
  constructor.
  - exact BF.empty.
  - intro hq;pose proof(hq BS.B.quotRaw(or_introl eq_refl))as he;discriminate.
  - intros c ci hf;discriminate.
  - reflexivity.
  - intros c ci hf;discriminate.
  - exact SourceScopes.empty.
  - intros phi c hc hs;discriminate.
  - intros phi c hc hs;discriminate.
Qed.
Theorem core : forall env(m:EnvModel env),Holds env m ->forall phi fuel mode,
  verifiedChecks mode=true ->SourceKnot.Sound env m phi(pureKnot mode fuel).
Proof.
  intros env m h;exact(@SourcePartialKnot.sound V C M H env m
    (whole env m h)(dependency env m h)(agreement env m h)(tables env m h)
    (shape env m h)(scoped env m h)(structural env m h)(wf env m h)).
Qed.
Lemma ordinary_agreement : forall env(m:EnvModel env)ci(out:EnvModel(BS.B.addConstant ci env)),
  Agreement env(em_cval m) ->Name_mem(ci_name ci)reservedBasisNames=false ->
  EnvironmentGrowth.Grows env(em_cval m)(BS.B.addConstant ci env)(em_cval out) ->
  Agreement(BS.B.addConstant ci env)(em_cval out).
Proof.
  intros env m ci out old hn hg c found hf hb phi.
  destruct(Env_find_prepend_inv env ci found c hf)as[[he hc]|[hne hold]].
  - subst c;pose proof(BE.all_reserved _ _ hb)as hr;rewrite hn in hr;discriminate.
  - transitivity(em_cval m c phi);[exact(proj2(EnvironmentGrowth.grows_find_value hg c hold)phi)|].
    exact(old c found hold hb phi).
Qed.
Definition basis : forall env(m:EnvModel env),Holds env m ->forall kind out,
  BS.check env kind=ret out ->{outModel:EnvModel out & Holds out outModel}.
Proof.
  intros env m old kind out h;destruct(BS.run env kind out h)as[hp[hf ->]].
  exists(BS.installedModel C M H env m kind hp hf).
  pose proof(BS.growth C M H env m kind hp hf)as hg;constructor.
  - apply BP.whole;[exact(whole env m old)|exact hf].
  - apply BP.basis_dependency;[exact(whole env m old)|exact hp|exact hf|exact(dependency env m old)].
  - intros c ci hfind hbase phi;destruct(BP.installed_inv _ env c ci hfind)as[hi|hold].
    + destruct(@Env_find_In _ c ci hfind)as[_ <-];apply BF.installed_value;exact hi.
    + transitivity(em_cval m c phi);[exact(proj2(EnvironmentGrowth.grows_find_value hg c hold)phi)|].
      exact(agreement env m old c ci hold hbase phi).
  - rewrite BP.installed_tables;exact(tables env m old).
  - apply BP.shape;exact(shape env m old).
  - apply BP.scoped;exact(scoped env m old).
  - eapply NatEquationInvariant.conservative;[exact hg| |exact(structural env m old)].
    intros c hc hs;exact(basis_stored_reflect env kind c hs).
  - eapply NatWfInvariant.conservative;[exact hg| |exact(wf env m old)].
    intros c hc hs;exact(basis_stored_reflect env kind c hs).
Defined.
Definition definition : forall env(m:EnvModel env),Holds env m ->forall fuel mode pins cv value hint env',
  verifiedChecks mode=true ->NatDefinitionStage.check(checkerOps(pureKnot mode fuel))pins env cv value hint=ret env' ->
  {out:EnvModel env' & Holds env' out}.
Proof.
  intros env m old fuel mode pins cv value hint env' hv hr.
  set(calls:=fun phi=>core env m old phi fuel mode hv).
  destruct(@NatCertifiedDefinition.install V ST env m(pureKnot mode fuel)calls pins cv value hint env'
    (scoped env m old)(structural env m old)(wf env m old)hr)as[out[hg[hs[hn hw]]]].
  destruct(NatDefinitionStage.run(checkerOps(pureKnot mode fuel))pins env cv value hint env' hr)as[hc[hh[hout rest]]].
  assert(hreserved:Name_mem(cv_name cv)reservedBasisNames=false).
  { exact(proj1(proj2(checkConstantVal_inv _ env cv hc))). }
  exists out;constructor.
  - rewrite hout;apply BP.ordinary_whole;[exact(whole env m old)|exact hreserved].
  - rewrite hout;apply BP.ordinary_dependency;[exact hreserved|exact(dependency env m old)].
  - subst env';eapply ordinary_agreement;[exact(agreement env m old)|exact hreserved|exact hg].
  - exact(eq_trans(SourceOrdinaryShape.growth_tables _ _ _ _ hg)(tables env m old)).
  - rewrite hout;apply SourceOrdinaryShape.cons;[exact(shape env m old)|reflexivity].
  - exact hs.
  - exact hn.
  - exact hw.
Defined.
Definition other_value : forall env(m:EnvModel env),Holds env m ->forall fuel mode cv value ci,
  verifiedChecks mode=true ->toConstantVal ci=cv ->const_value ci=None ->SourceOrdinaryShape.dataInfo ci=false ->
  checkConstantVal(checkerOps(pureKnot mode fuel))env cv=ret tt ->
  SourceValues.checkValue(checkerOps(pureKnot mode fuel))env cv value=ret tt ->
  {out:EnvModel(BS.B.addConstant ci env) & Holds(BS.B.addConstant ci env)out}.
Proof.
  intros env m old fuel mode cv value ci hv hci hn hd hc hh.
  set(calls:=fun phi=>core env m old phi fuel mode hv).
  assert(hvalue:forall v,const_value ci=Some v ->v=value)by(intros v he;rewrite hn in he;discriminate).
  destruct(@SourceValues.install_growth V ST env m(pureKnot mode fuel)calls cv value ci hci hvalue hc hh)
    as[out[hg hread]].
  assert(hreserved:Name_mem(ci_name ci)reservedBasisNames=false).
  { change(Name_mem(cv_name(toConstantVal ci))reservedBasisNames=false);rewrite hci.
    exact(proj1(proj2(checkConstantVal_inv _ env cv hc))). }
  exists out;constructor.
  - apply BP.ordinary_whole;[exact(whole env m old)|exact hreserved].
  - apply BP.ordinary_dependency;[exact hreserved|exact(dependency env m old)].
  - eapply ordinary_agreement;[exact(agreement env m old)|exact hreserved|exact hg].
  - exact(tables env m old).
  - apply SourceOrdinaryShape.cons;[exact(shape env m old)|exact hd].
  - apply SourceScopes.cons;[exact(scoped env m old)|].
    exact(SourceScopes.checked(checkerOps(pureKnot mode fuel))env cv value ci hci hvalue hc hh).
  - eapply NatEquationInvariant.conservative;[exact hg| |exact(structural env m old)].
    intros c hname hs;exact(SourceOrdinaryInvariant.stored_reflect env ci hn c hs).
  - eapply NatWfInvariant.conservative;[exact hg| |exact(wf env m old)].
    intros c hname hs;exact(SourceOrdinaryInvariant.stored_reflect env ci hn c hs).
Defined.
End Invariant.
End SourcePartialInvariant.
Print Assumptions SourcePartialInvariant.basis.
Print Assumptions SourcePartialInvariant.definition.
Print Assumptions SourcePartialInvariant.other_value.
