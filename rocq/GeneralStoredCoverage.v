(** The actual accepted block extends complete coverage by exactly its
    newly stored presentation, preserving all old container metadata. *)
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
  GeneralStoredValueFrames GeneralStoredConstructorParams SourceModelExtension SpineModel FlatBlockValues CtorReturn CtorDataExtraction CheckedContainerRows GeneralBlockContainerNames
  StoredContainerCoverage StoredContainerGrowth BlockHoleFacts GeneralStoredMetadata StoredCoverageTransport
  GeneralBlockUnits NullaryEtaMetadata SourceTableModel TemporarySyntaxScopes FormerLookupFacts GeneralConstructedFields.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredCoverage.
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
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Definition first_extension:=GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result.
Hypothesis tail:checkBlockTail ops decl q=ret out.
Lemma first_lookup:forall name cv caps,Env_find out name=Some(CIInd cv caps)->Env_find env1 name=Some(CIInd cv caps).
Proof.
  intros name cv caps found;destruct(checkBlockTail_run _ _ _ _ tail)as[rows[recs[hi[hr tables]]]].
  rewrite(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ tables))in found.
  apply GeneralBlockUnits.recursor_back in found;exact(NullaryEtaMetadata.block_back _ _ _ _ _ _ found).
Qed.
Lemma new_member:forall name cv caps,Env_find out name=Some(CIInd cv caps)->Env_find env name=None->
  exists m,m<D.members datum /\D.member datum m=name.
Proof.
  intros name cv caps found absent;pose proof(first_lookup name cv caps found)as first_found.
  destruct(in_dec Name_eq_dec name(ctxNames ctx))as[hin|hout].
  - apply In_nth_error in hin as[m hm];exists m;split.
    + change(m<length(ctxNames ctx));apply nth_error_Some;rewrite hm;discriminate.
    + exact(nth_error_nth _ _ NAnon hm).
  - rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run)in first_found.
    rewrite FormerLookupFacts.other in first_found.
    + rewrite absent in first_found;discriminate.
    + rewrite(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run);exact hout.
Qed.
Theorem extend:forall previous,
  StoredContainerGrowth.ConstructorNames env->StoredCoverageTransport.AllFamilies env previous->StoredCoverageTransport.Metadata env previous->
  StoredContainerGrowth.ConstructorNames out /\
  StoredCoverageTransport.AllFamilies out(previous++[datum]) /\StoredCoverageTransport.Metadata out(previous++[datum]).
Proof.
  intros previous ctorNames families metadata.
  pose proof(GeneralConstructedFields.old_extension C M H env old ops rawp q out result)as growth.
  assert(lookup:forall n ci,Env_find env n=Some ci->Env_find out n=Some ci).
  { intros n ci found;exact(SourceModelExtension.lookup _ _ _ _ growth n ci found). }
  split.
  - eapply GeneralBlockContainerNames.installed with(decl:=decl);eassumption.
  - split.
    + apply(StoredCoverageTransport.extend_families V env out previous[datum]lookup families).
      intros name cv caps found absent nq;exists datum;split;[left;reflexivity|exact(new_member name cv caps found absent)].
    + apply(StoredCoverageTransport.extend_metadata V env out previous[datum]lookup ctorNames metadata).
      intros target find d[<-|impossible];[|contradiction].
      eapply GeneralStoredMetadata.metadata with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Indices.
End GeneralStoredCoverage.
Print Assumptions GeneralStoredCoverage.extend.
