(** Actual constructor inference at the constructed reached-group
    context. The source annotation and satisfaction premises are derived
    from the stored signatures and candidate tuple, so no framed crest
    typing conclusion is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping HoleMono Tuple SourceFrame SourceContext SourceClaims
  SourceVariableBindings SourceOpenBindings SourceBindingContext ParameterContextBridge SourceFramedReading
  NestedPosDeriv NestedSubstitutionReading StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerGroup StoredGroupValues StoredNestedContext StoredNestedBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredNestedCrest.
Import BlockInstallation BlockPositivity OpenTyping SourceVariableBindings.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem framed:forall vars us ds grp c j cv np nf crest ty u,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(Known vars)ds->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env(length vars+length grp)crest=ret ty->opEnsureSort ops env(length vars+length grp)ty=ret u->
  ParameterContextBridge.FramedType cval env phi(ContextOf(vars++NestedPositivity.grpHoles(length vars)grp))
    (length vars+length grp)crest.
Proof.
  intros vars us ds grp c j cv np nf crest ty u group stored bound frames known run inferred sorted.
  destruct(StoredNestedBindings.crest C M H env cval ctx datum syntax lookup vars us ds grp c j cv np nf crest
    group stored bound frames known run)as[bindings[frame visible]].
  pose proof(exact_bindings _ _ visible)as exact;rewrite length_app,StoredNestedContext.holes_length in exact.
  assert(count:length(ContextOf(vars++NestedPositivity.grpHoles(length vars)grp))=length vars+length grp).
  { rewrite context_length,length_app,StoredNestedContext.holes_length;reflexivity. }
  destruct(SourceBindingContext.context cval env phi _ _ _ count frame exact)as[context leaves].
  split;[exact frame|split;[exact context|]].
  intros rho sat;split;[exact(leaves rho sat)|].
  destruct(SourceBindingContext.type_in_universe env model phi ops infer sort _ _ ty u _ rho
    inferred sorted count frame exact sat)as[denoted typed];split;[exact denoted|exact(IsTy_of_mem_typeU typed)].
Qed.
Theorem typed:forall vars us ds grp c j cv np nf crest ty u,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->length ds=np->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(Known vars)ds->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env(length vars+length grp)crest=ret ty->opEnsureSort ops env(length vars+length grp)ty=ret u->
  forall rho base X,
  Sat cval env phi(ContextOf vars)rho->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi(length vars)rho ds in
  let params:=HoleMonotonicity.consList ps base in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi params)X->
  SourceFramedReading.At env model phi(HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho)
    (length vars+length grp)crest.
Proof.
  intros vars us ds grp c j cv np nf crest ty u group stored count bound frames known run inferred sorted
    rho base X old arguments psi ps params sat candidate.
  exists(ContextOf(vars++NestedPositivity.grpHoles(length vars)grp));split.
  - exact(framed vars us ds grp c j cv np nf crest ty u group stored bound frames known run inferred sorted).
  - exact(StoredNestedContext.satisfied C M H env cval ctx datum clause signature syntax readings lookup
      vars us ds grp c j cv np nf group stored count frames phi rho base X old arguments sat candidate).
Qed.
End Reading.
End SourceStoredNestedCrest.
Print Assumptions SourceStoredNestedCrest.typed.
