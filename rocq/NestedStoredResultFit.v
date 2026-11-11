(** The checked constructor return determines the member and index arity.
    Its actual retained result fits that member at every candidate tuple. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  OpenTyping SourceKnot AcceptedBlockMetadata NestedRootData NestedDataRows NestedConstructorReturn NestedCandidateIndexFit SourceNestedBlockAccessibility SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredResultFit.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping.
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
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(fun m=>nth m(passSorts q)[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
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
Definition normal psi:=SourceKnot.whnf_sound env1 first psi(CoreKnot.pureKnot mode fuel)
  (NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result psi mode fuel verified).
Lemma ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)(nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Proof. eapply AcceptedBlockMetadata.constructor_runs with(ops:=ops)(env0:=env)(rawp:=rawp)(isRec:=isRec)(cvs:=cvs)(holes:=holes);
  first[eassumption|exact block_run|exact context_run|exact unique|exact index_fields|exact groups_run]. Qed.
Lemma levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.constructor_levels _ _ _ _ _ _ _ _ _ _ _ shape block_run context_run _ _ groups_run). Qed.
Lemma returns:forall m,m<length(ctxNames ctx)->forall d,In d(data m)->exists ty,
  getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty /\
  length(getAppArgs(NestedRootData.result d))=length(ids m).
Proof.
  intros m hm d hd.
  destruct(NestedDataRows.datum _ _ _ _ _ _ alignment m d hd)as[cs[j[cv[nf[hc[hj matching]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hc))j cv nf hj)as[sorts[hs hrun]].
  exact(NestedConstructorReturn.block p cvs(Env_find env1)ctx holes context_run ops env1 env1 cv nf _
    _ m(length(ids m))(ctxSort ctx)(InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)cv sorts d
    hl(ConstructorBatchFacts.findNameIdx_nth _ unique m hm)hrun matching).
Qed.
Theorem candidate:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X->forall m,m<StoredLfpDatum.width datum->
  forall j,j<StoredLfpDatum.constructorCount datum m->forall xs,
  HoleMonotonicity.SpineFit cval env1 psi(StoredLfpDatum.frame C M H datum psi rho X)(StoredLfpDatum.fields datum psi m j)xs->
  HoleMonotonicity.SpineFit cval env1 psi rho(ids m)
    (map(interp cval env1 psi(HoleMonotonicity.consList xs(StoredLfpDatum.frame C M H datum psi rho X)))(StoredLfpDatum.resultIndices datum psi m j)).
Proof.
  intros psi rho sat X hx m hm j hj xs fit.
  change(j<length(SourceNestedBlockAccessibility.fields ctx data m))in hj.
  unfold SourceNestedBlockAccessibility.fields in hj;rewrite length_map in hj.
  set(d:=nth j(data m)NestedRootData.default).
  assert(hd:In d(data m))by(apply nth_In;exact hj).
  assert(selected:StoredLfpDatum.fields datum psi m j=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) d).
  { change(nth j(map((fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)))(data m))[]=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) d).
    rewrite nth_indep with(d':=(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)) NestedRootData.default)by(rewrite length_map;exact hj).
    exact(map_nth(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))(data m)NestedRootData.default j). }
  assert(selectedResult:StoredLfpDatum.resultIndices datum psi m j=(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))) d).
  { change(nth j(map((fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))))(data m))[]=(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))) d).
    rewrite nth_indep with(d':=(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d))) NestedRootData.default)by(rewrite length_map;exact hj).
    exact(map_nth(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)))(data m)NestedRootData.default j). }
  rewrite selectedResult.
  pose proof(NestedStoredFields.frame C M H env old mode fuel decl rawp q out result TupleExt psi rho X)as frameEq.
  rewrite frameEq in fit|-*.
  rewrite selected in fit.
  destruct(returns m hm d hd)as[ty[head arity]].
  eapply(NestedCandidateIndexFit.spine_fit C M H env1 first psi ops ctx(w psi)(u psi)ids rho holes(normal psi)X hx m d ty hm
    (NestedStoredFieldReading.checked C M H env old mode fuel sourceNp decl rawp q out result shape m hm d hd));try eassumption.
  eapply NestedStoredFields.reading with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Indices.
End NestedStoredResultFit.
Print Assumptions NestedStoredResultFit.candidate.
