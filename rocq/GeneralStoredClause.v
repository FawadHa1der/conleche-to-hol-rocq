(** Every stored LFP clause is derived for the actual accepted flat block
    and the identical final model that the checker construction installs. *)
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
  GeneralStoredLeaf GeneralStoredConstructorValue GeneralStoredOperator GeneralStoredIndices
  GeneralStoredResultFit ConstructorDecoding HoleAcc TaggedSum.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredClause.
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
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Theorem clause:D.Clause C M H datum(em_cval final).
Proof.
  constructor.
  - cbn[D.members D.width GeneralStoredDatum.datum StoredIndexedDatum.datum];lia.
  - eapply GeneralStoredIndices.graded with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - eapply GeneralStoredFields.maps with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - eapply GeneralStoredOperator.accessible with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - eapply GeneralStoredOperator.fibre with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - eapply GeneralStoredLeaf.leaf with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - intros psi hz c j fs;change(IndexedConstructors.injection C M(w psi)j fs=P.pt C M).
    change(w psi=0)in hz;rewrite hz;reflexivity.
  - intros psi hw c hc j fs j' fs' hj hj' hl hl' he.
    change(IndexedConstructors.injection C M(w psi)j fs=IndexedConstructors.injection C M(w psi)j' fs')in he.
    change(w psi<>0)in hw;destruct(w psi);[contradiction|].
    apply(TaggedSums.inj_inj C M H)in he as[htags hfields].
    apply(TupleTowers.mkTower_inj C M H)in hfields;split;[exact htags|apply app_inv_tail in hfields;exact hfields].
  - eapply GeneralStoredConstructorValue.value with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - intros m hm psi;change(length(AcceptedMotiveRange.parameters cvs ctx m)=length(GeneralStoredParameters.common C M H env old mode fuel rawp q out result)).
    rewrite(GeneralStoredParameters.length_common C M H env old mode fuel rawp q out result).
    exact(GeneralBlockReadings.parameter_length C M H env old mode fuel rawp q out result m hm).
  - intros m hm psi rho hs;exact(proj1(GeneralStoredParameters.contexts C M H env old mode fuel rawp q out result installed verified m hm psi rho)hs).
  - intros m hm psi rho hs;exact(proj2(GeneralStoredParameters.contexts C M H env old mode fuel rawp q out result installed verified m hm psi rho)hs).
  - intros psi rho hs m hm j hj fs hfit.
    eapply GeneralStoredResultFit.candidate with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    apply(Tuples.lfpTuple_mem C M H).
  - intros psi hw c j fs;change(IndexedConstructors.injection C M(w psi)j fs<>P.pt C M).
    change(w psi<>0)in hw;destruct(w psi);[contradiction|].
    intro he;exact(P.pt_ne_kpair M H _ _(eq_sym he)).
  - intros psi psi' hw hw' c j fs.
    change(IndexedConstructors.injection C M(w psi)j fs=IndexedConstructors.injection C M(w psi')j fs).
    change(w psi<>0)in hw;change(w psi'<>0)in hw';destruct(w psi),(w psi');try contradiction;reflexivity.
  - eapply GeneralStoredFields.graded with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Indices.
End GeneralStoredClause.
Print Assumptions GeneralStoredClause.clause.
