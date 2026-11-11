(** Per-constructor transfer for a reached stored container. The nested
    telescope induction supplies monotonicity of its actual retained
    fields. Source result guards, substitution, candidate context typing
    and frozen support then transfer the entire stored constructor fit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping FlatTeleAcc HoleMono Tuple CtorReturn SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings SourceFramedReading NestedPosDeriv NestedPosShape SourceNestedReading
  NestedSubstitutionReading StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading
  StoredContainerCoverage StoredContainerGroup StoredGroupValues StoredNestedBindings SourceStoredNestedCrest
  SourceStoredNestedConstructor StoredNestedResult NestedResultAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedConstructorTransfer.
Import BlockInstallation BlockPositivity OpenTyping.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem constructor:forall vars us ds grp c j cv np nf crest ty u prog kinds fields res ts,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->c<StoredLfpDatum.members datum->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  NoDup(cv_lparams cv)->length us=length(cv_lparams cv)->length ds=np->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env(length vars+length grp)crest=ret ty->opEnsureSort ops env(length vars+length grp)ty=ret u->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele prog(length vars+length grp)nf 0 crest kinds fields res)ts->
  forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(length vars+length grp)e))(getAppArgs res)=true->
  forall r,
  HoleMonotonicity.TeleMonoOn cval env phi r(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)->
  HoleMonotonicity.AgreesOff r(HoleMonotonicity.closedHoles(length vars+length grp)(ctxNumParams ctx)(length vars+length grp))->
  forall rho rho' base base' X Y,
  Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->Sat cval env phi(SourceVariableBindings.ContextOf vars)rho'->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a))->
  (forall a,In a ds->WellDenoted cval env phi rho'(readAt(length vars)a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)base in
  let params':=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho' ds)base' in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  let target':=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params' Y)rho' in
  StoredLfpDatum.ParameterSat C M H datum psi params->StoredLfpDatum.ParameterSat C M H datum psi params'->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params)X->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params')Y->
  r target target'->forall t xs,
  StoredLfpDatum.Fits C M H datum psi params X t c j xs->StoredLfpDatum.Fits C M H datum psi params' Y t c j xs.
Proof.
  intros vars us ds grp c j cv np nf crest ty u prog kinds fields res ts group selected stored bound frames known unique levels count run
    inferred sorted deriv guard r monotone agreement rho rho' base base' X Y old old' arguments arguments'
    psi params params' target target' sat sat' candidate candidate' related t xs[ctor[small result]].
  pose proof(SourceStoredNestedConstructor.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    infer sort normal vars us ds grp c j cv np nf crest ty u prog kinds fields res ts group bound frames known stored unique levels count run
    inferred sorted deriv rho base X old arguments sat candidate xs)as fields_small.
  pose proof(SourceStoredNestedConstructor.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    infer sort normal vars us ds grp c j cv np nf crest ty u prog kinds fields res ts group bound frames known stored unique levels count run
    inferred sorted deriv rho' base' Y old' arguments' sat' candidate' xs)as fields_large.
  assert(large:HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi params' Y)(StoredLfpDatum.fields datum psi c j)xs).
  { apply(proj1 fields_large);apply(HoleMonotonicity.spineFit_mono cval env phi _ r monotone target target' xs related).
    exact(proj2 fields_small small). }
  split;[exact ctor|split;[exact large|]].
  destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf stored)as[a[canon[free data]]].
  assert(size:length xs=nf).
  { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ small)as size.
    rewrite(proj1(proj2(data psi)))in size;exact size. }
  destruct(StoredNestedBindings.crest C M H env cval ctx datum syntax lookup vars us ds grp c j cv np nf crest
    group stored bound frames known run)as[_[framed _]].
  pose proof(StoredNestedResult.constructor C M H env model phi ops ctx datum syntax readings metadata
    (length vars)us ds grp c j cv np nf crest prog kinds fields res ts group selected frames stored unique levels count run deriv framed
    rho base X xs size)as indices.
  pose proof(StoredNestedResult.constructor C M H env model phi ops ctx datum syntax readings metadata
    (length vars)us ds grp c j cv np nf crest prog kinds fields res ts group selected frames stored unique levels count run deriv framed
    rho' base' Y xs size)as indices'.
  pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as output.
  cbn[NestedPosShape.TelescopeOutput]in output;rewrite Nat.add_0_r in output;destruct(output framed)as[_[resframe _]].
  pose proof(NestedResultAgreement.arguments cval env phi(length vars+length grp)(ctxNumParams ctx)(length vars+length grp)nf(ctxNames ctx)res
    resframe guard target target'(agreement _ _ related)xs size)as same.
  assert(equal_indices:map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList xs(StoredLfpDatum.frame C M H datum psi params X)))(StoredLfpDatum.resultIndices datum psi c j)=
    map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList xs(StoredLfpDatum.frame C M H datum psi params' Y)))(StoredLfpDatum.resultIndices datum psi c j)).
  { etransitivity;[symmetry;exact indices|];etransitivity;[exact same|exact indices']. }
  intros l limit;destruct(result l limit)as[e[entry value]];exists e;split;[exact entry|].
  pose proof(f_equal(fun es=>nth_error es l)equal_indices)as equal;cbn beta in equal;rewrite!nth_error_map,entry in equal;cbn[option_map]in equal;injection equal as equal.
  etransitivity;[symmetry;exact equal|exact value].
Qed.
End Transfer.
End SourceNestedConstructorTransfer.
Print Assumptions SourceNestedConstructorTransfer.constructor.
