(** Actual constructor parameter comparisons turn the common stored
    parameter fit into the named constructor's own parameter fit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceKnot NestedRootData NestedSemanticData NestedDataRows SourceNestedBlockAccessibility NestedStoredResultFit SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  ConstructorParameterFit SourceDeclaration BoundedTelescopeFrames SourceFrame CtorCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredConstructorParams.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(fun m=>nth m(passSorts q)[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition abs_run:=NestedPassFacts.absolute _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Lemma ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)(nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Proof. apply NestedStoredResultFit.ctor_runs. Qed.
Definition current psi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result psi mode fuel verified.
Definition equal:=SourceServices.defeq env1 first(CoreKnot.pureKnot mode fuel)current.
Definition types1 psi cv checked rho:=SourceServices.checked_type env1 first(CoreKnot.pureKnot mode fuel)current cv checked psi rho.
Lemma selected:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->exists sorts,
  checkSumCtor ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)cv nf(nth m cvs InductiveBlocks.defaultCV)=ret(cv,sorts).
Proof.
  intros m cs hc j cv nf hj.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hc))j cv nf hj)as[sorts[hs run]].
  exists sorts;exact run.
Qed.
Theorem fitted:forall m cs,m<length(ctxNames ctx)->nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  forall psi rho ps,HoleMonotonicity.SpineFit cval env1 psi rho(StoredLfpDatum.params datum psi)ps->
    HoleMonotonicity.SpineFit cval env1 psi rho(FormerCheckFacts.parameters(ctxNumParams ctx)cv)ps.
Proof.
  intros m cs hm hc j cv nf hj psi rho ps fit.
  pose proof(NestedStageReadings.names C M H env old mode fuel decl rawp q out result)as names.
  assert(member:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';rewrite <-names,length_map in hm;exact hm. }
  pose proof(NestedStoredParameters.fitted C M H env old mode fuel decl rawp q out result installed verified psi rho ps fit m _ member)as formerfit.
  destruct(AcceptedHoleContext.member_facts C M H env env1 old first psi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth(types psi)index_fields m _ member)as[hfree[hbound[strip[sort'[len typed]]]]].
  destruct(selected m cs hc j cv nf hj)as[sorts run].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run)as ctorstrip.
  apply(proj2(ConstructorParameterFit.constructor_fit env1 first psi ops(equal psi)(types1 psi)
    env1 _ _ _ _ _ _ _ cv nf _ cv sorts _ _ _ _ run hfree hbound typed strip ctorstrip rho ps));exact formerfit.
Qed.
Theorem scope:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  length(FormerCheckFacts.parameters(ctxNumParams ctx)cv)=ctxNumParams ctx /\
  BoundedTelescopeFrames.Bounded 0(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros m cs hc j cv nf hj;destruct(selected m cs hc j cv nf hj)as[sorts run].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run)as ctorstrip.
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ ctorstrip)as[len rebuild];split;[exact len|].
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run)))as checked.
  destruct(SourceDeclaration.checked_scope _ _ _ checked)as[hl[hfree hbound]].
  assert(closed:looseBVarsBounded 0(cv_type cv)=true)by(apply SourceFrame.bounded_spec;lia).
  rewrite <-rebuild in closed;exact(proj1(BoundedTelescopeFrames.pis _ _ _ closed)).
Qed.
End Indices.
End NestedStoredConstructorParams.
Print Assumptions NestedStoredConstructorParams.fitted.
