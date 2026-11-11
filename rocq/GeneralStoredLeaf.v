(** The actual named final former realizes the stored carrier at every
    fitted parameter and index spine, including arbitrary base contexts. *)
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
  GeneralStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall
  GeneralStoredValueFrames ReadNameSupport GrowingReading SourceModelExtension SpineModel FlatBlockValues CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredLeaf.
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
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation own:=(AcceptedMotiveRange.parameters cvs ctx).
Lemma assigned:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  em_cval final name psi=CurriedFormerInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base(own m)m.
Proof.
  intros m name hn psi.
  assert(hm:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hn;discriminate).
  assert(metadata:exists ci,Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx).
  { eapply GeneralBlockReadings.metadata with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  destruct metadata as[ci[found levels]].
  rewrite(SourceModelExtension.leaf _ _ _ _(GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result)name ci found psi).
  rewrite(GeneralBlockConstruction.former_values C M H env old ops rawp q out result m name hn psi).
  apply(ReadNameSupport.former C M H(em_cval old)cval env env1
    (GrowingReading.lookup _ _ _ _ growth)(GrowingReading.values _ _ _ _ growth)).
  - eapply GeneralBlockReadings.resolved with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - exact hm.
Qed.
Theorem leaf:forall m,m<D.members datum->forall psi rho ps is,
  HoleMonotonicity.SpineFit cval env1 psi rho(D.params datum psi)ps->
  HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps rho)(D.indexFields datum m psi)is->
  SpineModel.apps(em_cval final(D.member datum m)psi)(ps++is)=
    P.app C M(D.carrier C M H datum psi(HoleMonotonicity.consList ps rho)m)(TupleTowers.tupW C M(D.indexLevel datum m psi)is).
Proof.
  intros m hm psi rho ps is hp hi.
  assert(hn:nth_error(ctxNames ctx)m=Some(D.member datum m))by(apply nth_error_nth';exact hm).
  pose proof(GeneralBlockReadings.names C M H env old mode fuel rawp q out result)as names.
  assert(member:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';change(m<length(ctxNames ctx))in hm;rewrite <-names,length_map in hm;exact hm. }
  assert(hps:HoleMonotonicity.SpineFit cval env1 psi base(D.params datum psi)ps).
  { eapply GeneralStoredValueFrames.parameters;eassumption. }
  pose proof(GeneralStoredParameters.fitted C M H env old mode fuel rawp q out result installed verified psi base ps hps m _ member)as ownfit.
  assert(len:length ps=ctxNumParams ctx).
  { rewrite(ConstructorReturnReading.spineFit_length V ST cval env1 psi _ _ _ hp).
    exact(GeneralStoredParameters.length_common C M H env old mode fuel rawp q out result). }
  assert(agree:BoundedTelescopeFrames.Agree(ctxNumParams ctx)(HoleMonotonicity.consList ps rho)(HoleMonotonicity.consList ps base)).
  { rewrite <-len;replace(length ps)with(0+length ps)by lia;apply BoundedTelescopeFrames.cons_agree;intros i h;lia. }
  assert(indexfit:HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps base)(ids m)is).
  { apply(proj1(BoundedTelescopeFrames.fitted C M H cval env1 psi(ids m)(ctxNumParams ctx)
      (proj2(GeneralStoredScopes.former C M H env old mode fuel rawp q out result installed verified m hm))_ _ agree is));exact hi. }
  rewrite(assigned m _ hn psi),SpineModel.apps_append.
  etransitivity;[exact(f_equal(fun value=>SpineModel.apps value is)
    (CurriedFormerInstallation.curried_app C M H cval env1 psi ctx(w psi)(u psi)ids data base(own m)m ps ownfit))|].
  change(SpineModel.apps(MemberHoleFrames.holeFam C M H cval env1 psi(HoleMonotonicity.consList ps base)(ids m)
    (fun xs=>P.app C M(CurriedFormerInstallation.carrierAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base)m)
      (TupleTowers.tupW C M(u psi m)xs)))is=
    P.app C M(D.carrier C M H datum psi(HoleMonotonicity.consList ps rho)m)(TupleTowers.tupW C M(u psi m)is)).
  etransitivity;[exact(MemberHoleFrames.holeFam_app C M H cval env1 psi _ _ _ _ indexfit)|].
  f_equal;symmetry;eapply GeneralStoredValueFrames.carriers with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Indices.
End GeneralStoredLeaf.
Print Assumptions GeneralStoredLeaf.leaf.
