(** The accepted flat block supplies its stored operator fibre and a small
    accessibility support, including the complete dependent index guard. *)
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
  GeneralStoredResultFit GeneralStoredIndices StoredIndexedFibre StoredIndexedAccess IndexedFrameTransport
  IndexedCtorAccess HoleAcc HoleFitAcc FieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredOperator.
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
Theorem fibre:forall psi rho,D.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(w psi)(D.width datum)(D.indices C M H datum psi rho)X->
  forall m,m<D.width datum->forall t,P.mem C t(D.indices C M H datum psi rho m)->forall x,
  P.mem C x(P.app C M(D.operator datum psi rho X m)t)<->
    exists j fs,D.Fits C M H datum psi rho X t m j fs /\x=D.injection datum psi m j fs.
Proof.
  intros psi rho sat X hx m hm t ht x.
  apply(StoredIndexedFibre.fibre C M H).
  - eapply GeneralStoredIndices.bounded with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - intros j hj fs fit;eapply GeneralStoredResultFit.candidate with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - exact ht.
Qed.
Local Definition bound psi rho:=HoleFitAccessibility.blockBound C M H cval env1 psi(w psi)(length(ctxNames ctx))(u psi)ids rho
  (FlatBlockAccessibility.fields ctx data)
  (fun m j=>ConstructorFieldInvariants.ordOf(FlatBlockAccessibility.datumKinds(nth j(data m)FlatBlockAccessibility.defaultDatum)))
  (fun m j=>FlatTelescopeAccessibility.walkBounds C M H cval env1 psi(w psi)(hiAt ctx 0)
    (FlatBlockAccessibility.datumNormals(nth j(data m)FlatBlockAccessibility.defaultDatum))).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Theorem accessible:forall psi rho,D.ParameterSat C M H datum psi rho->exists B,
  (w psi<>0->P.mem C B(P.tg C M(w psi))) /\D.FitAcc C M H datum psi rho B.
Proof.
  intros psi rho sat;exists(bound psi rho);split.
  - apply(HoleFitAccessibility.blockBound_small C M H).
  - apply(StoredIndexedAccess.accessible C M H).
    + intros m hm;eapply GeneralStoredIndices.bounded with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    + intros X hx m hm j hj fs fit;eapply GeneralStoredResultFit.candidate with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    + eapply IndexedFrameTransport.accessible with(frame':=MemberHoleFrames.frame C M H cval env1 psi(length(ctxNames ctx))(u psi)ids rho).
      * exact(GeneralStoredFields.frame C M H env old mode fuel rawp q out result TupleExt psi rho).
      * apply(SourceFlatBlockAccessibility.accepted_fields_fitAcc C M H env1 first psi ops ctx(w psi)(u psi)ids rho data(normal psi)).
        -- intros m hm d hd;exact(GeneralBlockReadings.checked C M H env old mode fuel rawp q out result m hm d hd).
        -- intros m hm d hd;eapply GeneralStoredFieldReading.annotated with(sourceNp:=sourceNp)(decl:=decl);eassumption.
        -- intros m hm d hd;eapply GeneralStoredFieldReading.sized with(sourceNp:=sourceNp)(decl:=decl);eassumption.
        -- eapply GeneralBlockReadings.arity with(decl:=decl);eassumption.
        -- exact OccChoice.
Qed.
End Indices.
End GeneralStoredOperator.
Print Assumptions GeneralStoredOperator.accessible.
