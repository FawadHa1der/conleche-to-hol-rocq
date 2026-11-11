(** The actual full nested operator has a small accessibility support
    and exactly the stored dependent-index fibre. The constructed prior
    signed foundation and executed PosD checks supply every support law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims SourceKnot SourceServices
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds NestedConstructorConstruction NestedStageReadings
  NestedStoredParameters NestedStoredDatum NestedPassFacts SourceInstalledInvariant
  StoredLfpDatum HoleMono HoleFrame HoleAcc IndexedCtor IndexedCtorAccess
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceSignedContext SourceModelExtension
  NestedStoredIndices NestedStoredFieldReading NestedStoredFields NestedStoredResultFit NestedAcceptedOperator
  SourceNestedBlockAccessibility StoredIndexedFibre StoredIndexedAccess IndexedFrameTransport.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredOperator.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Operator.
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
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation data:=(fun m=>nth m dss[]).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun m=>Level_eval psi(AcceptedIndexBounds.level ctx rows m)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition abs_run:=NestedPassFacts.absolute _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Definition foundation0:=SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior).
Definition installed:=SourceFoundation.semantic C M H env old foundation0.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Definition foundation1:SourceSignedContext.Holds C M H env1 cval ctx:=
  SourceSignedContext.former C M H env old prior ops rawp isRec env1 cvs p ctx holes cval block_run context_run
    (SourceModelExtension.grows _ _ _ _ growth).
Definition current psi f:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result psi mode f verified.
Theorem fibre:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X->
  forall m,m<StoredLfpDatum.width datum->forall t,P.mem C t(StoredLfpDatum.indices C M H datum psi rho m)->forall x,
  P.mem C x(P.app C M(StoredLfpDatum.operator datum psi rho X m)t)<->
    exists j fs,StoredLfpDatum.Fits C M H datum psi rho X t m j fs /\x=StoredLfpDatum.injection datum psi m j fs.
Proof.
  intros psi rho sat X candidate m member t index x.
  apply(StoredIndexedFibre.fibre C M H).
  - eapply NestedStoredIndices.bounded with(sourceNp:=sourceNp);first[eassumption|exact installed].
  - intros j ctor fs fit;eapply NestedStoredResultFit.candidate with(sourceNp:=sourceNp);first[eassumption|exact installed].
  - exact index.
Qed.
Context(TreeMeta:P.Meta(Accessibility.BT V))(OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Theorem support:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->exists A,
  HoleAccessibility.SmallAt C M(w psi)A/\
  IndexedConstructorAccess.FitAcc C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)
    (MemberHoleFrames.indices C M H cval env1 psi(u psi)ids rho)
    (MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho)
    (SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data)A.
Proof.
  intros psi rho sat.
  destruct(NestedStoredParameters.reconstruct C M H env old mode fuel decl rawp q out result installed verified psi rho sat)
    as[values[base[len[agree fits]]]].
  pose proof(TupleExt _ _ agree)as equal;rewrite <-equal.
  eapply NestedAcceptedOperator.fit_accessible with(env0:=env)(model0:=old)(mode:=mode)(fuel:=fuel)(np:=sourceNp)(decl:=decl)
    (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=passCtors q)(sorts:=passSorts q).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact index_fields|exact groups_run|exact alignment|
    exact abs_run|exact growth|exact(types psi)|exact foundation1|exact(current psi)].
Qed.
Theorem accessible:forall psi rho,StoredLfpDatum.ParameterSat C M H datum psi rho->exists B,
  (w psi<>0->P.mem C B(P.tg C M(w psi))) /\StoredLfpDatum.FitAcc C M H datum psi rho B.
Proof.
  intros psi rho sat;destruct(support psi rho sat)as[B[small acc]].
  exists B;split;[exact small|].
  apply(StoredIndexedAccess.accessible C M H).
  - intros m member;eapply NestedStoredIndices.bounded with(sourceNp:=sourceNp);first[eassumption|exact installed].
  - intros X candidate m member j ctor fs fit;eapply NestedStoredResultFit.candidate with(sourceNp:=sourceNp);first[eassumption|exact installed].
  - eapply IndexedFrameTransport.accessible with(frame':=MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho).
    + exact(NestedStoredFields.frame C M H env old mode fuel decl rawp q out result TupleExt psi rho).
    + exact acc.
Qed.
End Operator.
End NestedStoredOperator.
Print Assumptions NestedStoredOperator.accessible.
