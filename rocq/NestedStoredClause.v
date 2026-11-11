(** Every stored LFP clause is derived for the actual accepted full nested block
    and the identical constructor-stage model that the checker construction installs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  Access SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  NestedStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall
  NestedStoredLeaf NestedStoredConstructorValue NestedStoredOperator NestedStoredIndices
  NestedStoredResultFit ConstructorDecoding HoleAcc TaggedSum.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredClause.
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
Local Abbreviation data:=(fun m=>nth m dss []).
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
Local Abbreviation final:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem clause:StoredLfpDatum.Clause C M H datum(em_cval final).
Proof.
  constructor.
  - cbn[StoredLfpDatum.members StoredLfpDatum.width NestedStoredDatum.datum StoredIndexedDatum.datum];lia.
  - eapply NestedStoredIndices.graded with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - eapply NestedStoredFields.maps with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - eapply NestedStoredOperator.accessible with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - eapply NestedStoredOperator.fibre with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - eapply NestedStoredLeaf.leaf with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - intros psi hz c j fs;change(IndexedConstructors.injection C M(w psi)j fs=P.pt C M).
    change(w psi=0)in hz;rewrite hz;reflexivity.
  - intros psi hw c hc j fs j' fs' hj hj' hl hl' he.
    change(IndexedConstructors.injection C M(w psi)j fs=IndexedConstructors.injection C M(w psi)j' fs')in he.
    change(w psi<>0)in hw;destruct(w psi);[contradiction|].
    apply(TaggedSums.inj_inj C M H)in he as[htags hfields].
    apply(TupleTowers.mkTower_inj C M H)in hfields;split;[exact htags|apply app_inv_tail in hfields;exact hfields].
  - eapply NestedStoredConstructorValue.value with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
  - intros m hm psi;change(length(AcceptedMotiveRange.parameters cvs ctx m)=length(NestedStoredParameters.common C M H env old mode fuel decl rawp q out result)).
    rewrite(NestedStoredParameters.length_common C M H env old mode fuel decl rawp q out result).
    exact(NestedStageReadings.parameter_length C M H env old mode fuel decl rawp q out result m hm).
  - intros m hm psi rho hs;exact(proj1(NestedStoredParameters.contexts C M H env old mode fuel decl rawp q out result installed verified m hm psi rho)hs).
  - intros m hm psi rho hs;exact(proj2(NestedStoredParameters.contexts C M H env old mode fuel decl rawp q out result installed verified m hm psi rho)hs).
  - intros psi rho hs m hm j hj fs hfit.
    eapply NestedStoredResultFit.candidate with(sourceNp:=sourceNp)(decl:=decl);try first[eassumption|exact installed].
    apply(Tuples.lfpTuple_mem C M H).
  - intros psi hw c j fs;change(IndexedConstructors.injection C M(w psi)j fs<>P.pt C M).
    change(w psi<>0)in hw;destruct(w psi);[contradiction|].
    intro he;exact(P.pt_ne_kpair M H _ _(eq_sym he)).
  - intros psi psi' hw hw' c j fs.
    change(IndexedConstructors.injection C M(w psi)j fs=IndexedConstructors.injection C M(w psi')j fs).
    change(w psi<>0)in hw;change(w psi'<>0)in hw';destruct(w psi),(w psi');try contradiction;reflexivity.
  - eapply NestedStoredFields.graded with(sourceNp:=sourceNp)(decl:=decl);first[eassumption|exact installed].
Qed.
End Indices.
End NestedStoredClause.
Print Assumptions NestedStoredClause.clause.
