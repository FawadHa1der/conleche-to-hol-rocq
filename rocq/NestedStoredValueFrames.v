(** The actual stored carrier and its constructed value agree under any
    change outside the finite parameter context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  NestedSemanticData NestedValueRepresentation SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  NestedStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredValueFrames.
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
Local Abbreviation actual psi rho:=(CurriedFormerInstallation.carrierAt C M H cval env1 psi ctx(w psi)(u psi)ids data rho).
Local Abbreviation actualFrame psi rho:=(CurriedFormerInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data rho).
Lemma carrier:forall psi rho m,m<StoredLfpDatum.width datum->StoredLfpDatum.carrier C M H datum psi rho m=actual psi rho m.
Proof.
  intros psi rho m bound;transitivity(NestedValueRepresentation.carrier C M H cval env1 psi ctx(w psi)(u psi)ids dss rho m).
  - apply(StoredIndexedCarrier.carrier C M H);assumption.
  - symmetry;apply NestedValueRepresentation.carrier_equal;exact bound.
Qed.
Lemma frame:forall psi rho,StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)=actualFrame psi rho.
Proof.
  intros psi rho;transitivity(NestedValueRepresentation.frame C M H cval env1 psi ctx(w psi)(u psi)ids dss rho).
  - apply(StoredIndexedCarrier.carrier_frame C M H);exact TupleExt.
  - apply TupleExt;intro i;symmetry;apply NestedValueRepresentation.frame_equal.
Qed.
Theorem carriers:forall psi rho rho',BoundedTelescopeFrames.Agree(ctxNumParams ctx)rho rho'->forall m,m<StoredLfpDatum.width datum->
  StoredLfpDatum.carrier C M H datum psi rho m=actual psi rho' m.
Proof.
  intros psi rho rho' agree m hm;rewrite carrier by exact hm.
  apply(BoundedBlockFrames.carrier_equal C M H cval env1 psi(ctxNumParams ctx)(length(ctxNames ctx))(w psi)(u psi)ids
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data));try assumption.
  - intros n hn;exact(proj2(NestedStoredScopes.former C M H env old mode fuel decl rawp q out result installed verified n hn)).
  - intros n hn fs hf;rewrite NestedSemanticData.fields in hf;eapply NestedStoredScopes.fields with(sourceNp:=sourceNp);eassumption.
  - intros n hn j hj e he;rewrite NestedSemanticData.fields in hj|-*;rewrite NestedSemanticData.results in he;
      eapply NestedStoredScopes.results with(sourceNp:=sourceNp);eassumption.
Qed.
Theorem frames:forall psi rho rho',BoundedTelescopeFrames.Agree(ctxNumParams ctx)rho rho'->
  BoundedTelescopeFrames.Agree(ctxNumParams ctx+length(ctxNames ctx))
    (StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho))(actualFrame psi rho').
Proof.
  intros psi rho rho' agree;rewrite frame.
  apply(BoundedBlockFrames.carrier_frames C M H cval env1 psi(ctxNumParams ctx)(length(ctxNames ctx))(w psi)(u psi)ids
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data));try assumption.
  - intros n hn;exact(proj2(NestedStoredScopes.former C M H env old mode fuel decl rawp q out result installed verified n hn)).
  - intros n hn fs hf;rewrite NestedSemanticData.fields in hf;eapply NestedStoredScopes.fields with(sourceNp:=sourceNp);eassumption.
  - intros n hn j hj e he;rewrite NestedSemanticData.fields in hj|-*;rewrite NestedSemanticData.results in he;
      eapply NestedStoredScopes.results with(sourceNp:=sourceNp);eassumption.
Qed.
Theorem parameters:forall psi rho rho' ps,HoleMonotonicity.SpineFit cval env1 psi rho(StoredLfpDatum.params datum psi)ps->
  HoleMonotonicity.SpineFit cval env1 psi rho'(StoredLfpDatum.params datum psi)ps.
Proof.
  intros psi rho rho' ps fit.
  apply(proj1(BoundedTelescopeFrames.fitted C M H cval env1 psi _ 0
    (NestedStoredScopes.common C M H env old mode fuel decl rawp q out result installed verified)rho rho' ltac:(intros i hi;lia)ps));exact fit.
Qed.
End Indices.
End NestedStoredValueFrames.
Print Assumptions NestedStoredValueFrames.frames.
