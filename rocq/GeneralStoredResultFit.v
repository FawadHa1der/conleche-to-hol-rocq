(** The checked constructor return determines the member and index arity.
    Its actual retained result fits that member at every candidate tuple. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredParameters GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  GeneralStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  GeneralStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredResultFit.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module D:=StoredLfpDatum.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation rows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(fun m=>nth m(passSorts q)[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Definition ctor_runs:=GeneralBlockReadings.ctor_runs C M H env old mode fuel rawp q out result.
Local Definition levels:=GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape.
Lemma returns:forall m,m<length(ctxNames ctx)->forall d,In d(data m)->exists ty,
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty /\
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m).
Proof.
  intros m hm d hd.
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[recorded[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hc))j cv nf hj)as[sorts[hs hrun]].
  exact(AcceptedConstructorReturn.accepted_block_return p cvs(Env_find env1)ctx holes context_run ops env1 env1 cv nf _
    _ m(length(ids m))(ctxSort ctx)(InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)cv sorts recorded d
    hl(ConstructorBatchFacts.findNameIdx_nth _ unique m hm)hrun hdata).
Qed.
Theorem candidate:forall psi rho,D.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(D.width datum)(D.indices C M H datum psi rho)X->forall m,m<D.width datum->
  forall j,j<D.constructorCount datum m->forall xs,
  HoleMonotonicity.SpineFit cval env1 psi(D.frame C M H datum psi rho X)(D.fields datum psi m j)xs->
  HoleMonotonicity.SpineFit cval env1 psi rho(ids m)
    (map(interp cval env1 psi(HoleMonotonicity.consList xs(D.frame C M H datum psi rho X)))(D.resultIndices datum psi m j)).
Proof.
  intros psi rho sat X hx m hm j hj xs fit.
  change(j<length(FlatBlockAccessibility.fields ctx data m))in hj.
  unfold FlatBlockAccessibility.fields in hj;rewrite length_map in hj.
  set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
  assert(hd:In d(data m))by(apply nth_In;exact hj).
  assert(selected:D.fields datum psi m j=FlatBlockAccessibility.normalFields ctx d).
  { change(nth j(map(FlatBlockAccessibility.normalFields ctx)(data m))[]=FlatBlockAccessibility.normalFields ctx d).
    rewrite nth_indep with(d':=FlatBlockAccessibility.normalFields ctx FlatBlockAccessibility.defaultDatum)by(rewrite length_map;exact hj).
    rewrite map_nth;reflexivity. }
  assert(selectedResult:D.resultIndices datum psi m j=FlatBlockAccessibility.resultIndices ctx d).
  { change(nth j(map(FlatBlockAccessibility.resultIndices ctx)(data m))[]=FlatBlockAccessibility.resultIndices ctx d).
    rewrite nth_indep with(d':=FlatBlockAccessibility.resultIndices ctx FlatBlockAccessibility.defaultDatum)by(rewrite length_map;exact hj).
    rewrite map_nth;reflexivity. }
  rewrite selectedResult.
  pose proof(GeneralStoredFields.frame C M H env old mode fuel rawp q out result TupleExt psi rho X)as frameEq.
  rewrite frameEq in fit|-*.
  rewrite selected in fit.
  destruct(returns m hm d hd)as[ty[head arity]].
  eapply(SourceCandidateIndexFit.spine_fit C M H env1 first psi ops ctx(w psi)(u psi)ids rho(normal psi)X hx m d ty hm
    (GeneralBlockReadings.checked C M H env old mode fuel rawp q out result m hm d hd));try eassumption.
  eapply GeneralStoredFields.reading with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Indices.
End GeneralStoredResultFit.
Print Assumptions GeneralStoredResultFit.candidate.
