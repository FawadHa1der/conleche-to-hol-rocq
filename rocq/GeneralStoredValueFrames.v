(** The actual stored carrier and its constructed value agree under any
    change outside the finite parameter context. *)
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
  GeneralStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  GeneralStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredValueFrames.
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
Local Abbreviation actual psi rho:=(CurriedFormerInstallation.carrierAt C M H cval env1 psi ctx(w psi)(u psi)ids data rho).
Local Abbreviation actualFrame psi rho:=(CurriedFormerInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data rho).
Lemma carrier:forall psi rho m,m<D.width datum->D.carrier C M H datum psi rho m=actual psi rho m.
Proof. intros;apply(StoredIndexedCarrier.carrier C M H);assumption. Qed.
Lemma frame:forall psi rho,D.frame C M H datum psi rho(D.carrier C M H datum psi rho)=actualFrame psi rho.
Proof. intros;apply(StoredIndexedCarrier.carrier_frame C M H);exact TupleExt. Qed.
Theorem carriers:forall psi rho rho',BoundedTelescopeFrames.Agree(ctxNumParams ctx)rho rho'->forall m,m<D.width datum->
  D.carrier C M H datum psi rho m=actual psi rho' m.
Proof.
  intros psi rho rho' agree m hm;rewrite carrier by exact hm.
  apply(BoundedBlockFrames.carrier_equal C M H cval env1 psi(ctxNumParams ctx)(length(ctxNames ctx))(w psi)(u psi)ids
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data));try assumption.
  - intros n hn;exact(proj2(GeneralStoredScopes.former C M H env old mode fuel rawp q out result installed verified n hn)).
  - intros n hn fs hf;eapply GeneralStoredScopes.fields with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - intros n hn j hj e he;eapply GeneralStoredScopes.results with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
Theorem frames:forall psi rho rho',BoundedTelescopeFrames.Agree(ctxNumParams ctx)rho rho'->
  BoundedTelescopeFrames.Agree(ctxNumParams ctx+length(ctxNames ctx))
    (D.frame C M H datum psi rho(D.carrier C M H datum psi rho))(actualFrame psi rho').
Proof.
  intros psi rho rho' agree;rewrite frame.
  apply(BoundedBlockFrames.carrier_frames C M H cval env1 psi(ctxNumParams ctx)(length(ctxNames ctx))(w psi)(u psi)ids
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data));try assumption.
  - intros n hn;exact(proj2(GeneralStoredScopes.former C M H env old mode fuel rawp q out result installed verified n hn)).
  - intros n hn fs hf;eapply GeneralStoredScopes.fields with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - intros n hn j hj e he;eapply GeneralStoredScopes.results with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
Theorem parameters:forall psi rho rho' ps,HoleMonotonicity.SpineFit cval env1 psi rho(D.params datum psi)ps->
  HoleMonotonicity.SpineFit cval env1 psi rho'(D.params datum psi)ps.
Proof.
  intros psi rho rho' ps fit.
  apply(proj1(BoundedTelescopeFrames.fitted C M H cval env1 psi _ 0
    (GeneralStoredScopes.common C M H env old mode fuel rawp q out result installed verified)rho rho' ltac:(intros i hi;lia)ps));exact fit.
Qed.
End Indices.
End GeneralStoredValueFrames.
Print Assumptions GeneralStoredValueFrames.frames.
