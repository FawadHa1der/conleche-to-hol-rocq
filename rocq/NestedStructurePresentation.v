(** A saturated actual structure former yields common parameter
    satisfaction and a fitted constructor payload in the stored carrier.
    No flat positivity or nonpoint assumption is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc HoleMono HoleFrame TupleTower SpineModel
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall SourceStructureFormer
  SourceSignedFoundation NestedConstructorConstruction NestedSemanticData NestedStoredDatum
  NestedStoredPresentation NestedStoredValueFrames StoredLfpDatum StoredParameterFit StoredCarrierPresentation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStructurePresentation.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)env1).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation data:=(NestedSemanticData.table(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m(passFormers q)InductiveBlocks.defaultCV)).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl raw q out result).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(AcceptedIndexBounds.level ctx rows m)).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition built:=NestedStoredPresentation.constructed C M H env old mode fuel sourceNp decl raw q out result
  shape prior verified TupleExt OccChoice TreeMeta.
Theorem presentation:forall phi base m ps,m<length(ctxNames ctx)->ids m=[]->
  length ps=length(AcceptedMotiveRange.parameters(passFormers q)ctx m)->
  let former:=CurriedFormerInstallation.curried C M H(em_cval first)env1 phi ctx(w phi)(u phi)ids data base
    (AcceptedMotiveRange.parameters(passFormers q)ctx m)m in
  IsTy(SpineModel.apps former ps)->forall x,x ∈ˢ SpineModel.apps former ps->
  HoleMonotonicity.SpineFit(em_cval first)env1 phi base(AcceptedMotiveRange.parameters(passFormers q)ctx m)ps /\
  StoredLfpDatum.ParameterSat C M H datum phi(HoleMonotonicity.consList ps base) /\
  exists j xs,StoredLfpDatum.Fits C M H datum phi(HoleMonotonicity.consList ps base)
    (StoredLfpDatum.carrier C M H datum phi(HoleMonotonicity.consList ps base))(TupleTowers.tupW C M(u phi m)[])m j xs /\
    x=StoredLfpDatum.injection datum phi m j xs.
Proof.
  intros phi base m ps member indices count former typed x value.
  destruct(SourceStructureFormer.saturated C M H(em_cval first)env1 phi ctx(w phi)(u phi)ids data base
    (AcceptedMotiveRange.parameters(passFormers q)ctx m)m ps indices count typed x value)as[fit carrier].
  split;[exact fit|].
  assert(sat:StoredLfpDatum.ParameterSat C M H datum phi(HoleMonotonicity.consList ps base)).
  { exact(StoredParameterFit.own_fitted C M H(em_cval middle)datum
      (NestedStoredPresentation.clause C M H _ _ _ built)(NestedStoredPresentation.signature C M H _ _ _ built)
      m phi base ps member fit). }
  split;[exact sat|].
  apply(StoredCarrierPresentation.presentation C M H datum(em_cval middle)
    (NestedStoredPresentation.clause C M H _ _ _ built)TupleExt TreeMeta phi(HoleMonotonicity.consList ps base)sat
    m(TupleTowers.tupW C M(u phi m)[])x member).
  - apply(MemberHoleFrames.indices_fit C M H(em_cval first)env1 phi(u phi)ids(HoleMonotonicity.consList ps base)m[]).
    rewrite indices;exact I.
  - rewrite(NestedStoredValueFrames.carrier C M H env old mode fuel decl raw q out result TupleExt phi
      (HoleMonotonicity.consList ps base)m member);exact carrier.
Qed.
End Presentation.
End NestedStructurePresentation.
Print Assumptions NestedStructurePresentation.presentation.
