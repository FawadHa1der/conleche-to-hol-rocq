(** The actual named final former realizes the stored carrier at every
    fitted parameter and index spine, including arbitrary base contexts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  NestedSemanticData SourceSignedFoundation SourceStoredFoundation SourceFoundation AcceptedBlockMetadata SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  NestedStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall
  NestedStoredValueFrames ReadNameSupport GrowingReading SourceModelExtension SpineModel FlatBlockValues CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredLeaf.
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
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation final:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Local Abbreviation own:=(AcceptedMotiveRange.parameters cvs ctx).
Lemma assigned:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  em_cval final name psi=CurriedFormerInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base(own m)m.
Proof.
  intros m name hn psi.
  assert(hm:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hn;discriminate).
  assert(metadata:exists ci,Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx).
  { exact(AcceptedBlockMetadata.metadata ops env env1 sourceNp decl rawp p isRec cvs ctx holes shape block_run context_run unique m name hn). }
  destruct metadata as[ci[found levels]].
  rewrite(SourceModelExtension.leaf _ _ _ _(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result))name ci found psi).
  rewrite(NestedConstructorConstruction.former_values C M H env old mode fuel decl rawp q out result m name hn psi).
  apply(ReadNameSupport.former C M H(em_cval old)cval env env1
    (GrowingReading.lookup _ _ _ _ growth)(GrowingReading.values _ _ _ _ growth)).
  - eapply NestedStageReadings.resolved with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - exact hm.
Qed.
Theorem leaf:forall m,m<StoredLfpDatum.members datum->forall psi rho ps is,
  HoleMonotonicity.SpineFit cval env1 psi rho(StoredLfpDatum.params datum psi)ps->
  HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps rho)(StoredLfpDatum.indexFields datum m psi)is->
  SpineModel.apps(em_cval final(StoredLfpDatum.member datum m)psi)(ps++is)=
    P.app C M(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps rho)m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is).
Proof.
  intros m hm psi rho ps is hp hi.
  assert(hn:nth_error(ctxNames ctx)m=Some(StoredLfpDatum.member datum m))by(apply nth_error_nth';exact hm).
  pose proof(NestedStageReadings.names C M H env old mode fuel decl rawp q out result)as names.
  assert(member:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';change(m<length(ctxNames ctx))in hm;rewrite <-names,length_map in hm;exact hm. }
  assert(hps:HoleMonotonicity.SpineFit cval env1 psi base(StoredLfpDatum.params datum psi)ps).
  { eapply NestedStoredValueFrames.parameters;first[eassumption|exact installed]. }
  pose proof(NestedStoredParameters.fitted C M H env old mode fuel decl rawp q out result installed verified psi base ps hps m _ member)as ownfit.
  assert(len:length ps=ctxNumParams ctx).
  { rewrite(ConstructorReturnReading.spineFit_length V ST cval env1 psi _ _ _ hp).
    exact(NestedStoredParameters.length_common C M H env old mode fuel decl rawp q out result). }
  assert(agree:BoundedTelescopeFrames.Agree(ctxNumParams ctx)(HoleMonotonicity.consList ps rho)(HoleMonotonicity.consList ps base)).
  { rewrite <-len;replace(length ps)with(0+length ps)by lia;apply BoundedTelescopeFrames.cons_agree;intros i h;lia. }
  assert(indexfit:HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps base)(ids m)is).
  { apply(proj1(BoundedTelescopeFrames.fitted C M H cval env1 psi(ids m)(ctxNumParams ctx)
      (proj2(NestedStoredScopes.former C M H env old mode fuel decl rawp q out result installed verified m hm))_ _ agree is));exact hi. }
  rewrite(assigned m _ hn psi),SpineModel.apps_append.
  etransitivity;[exact(f_equal(fun value=>SpineModel.apps value is)
    (CurriedFormerInstallation.curried_app C M H cval env1 psi ctx(w psi)(u psi)ids data base(own m)m ps ownfit))|].
  change(SpineModel.apps(MemberHoleFrames.holeFam C M H cval env1 psi(HoleMonotonicity.consList ps base)(ids m)
    (fun xs=>P.app C M(CurriedFormerInstallation.carrierAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base)m)
      (TupleTowers.tupW C M(u psi m)xs)))is=
    P.app C M(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps rho)m)(TupleTowers.tupW C M(u psi m)is)).
  etransitivity;[exact(MemberHoleFrames.holeFam_app C M H cval env1 psi _ _ _ _ indexfit)|].
  f_equal;symmetry;eapply NestedStoredValueFrames.carriers with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
Qed.
End Indices.
End NestedStoredLeaf.
Print Assumptions NestedStoredLeaf.leaf.
