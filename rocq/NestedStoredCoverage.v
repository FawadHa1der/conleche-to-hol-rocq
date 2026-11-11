(** The actual accepted block extends complete coverage by exactly its
    newly stored presentation, preserving all old container metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  NestedConstructorConstruction NestedStageReadings NestedStoredParameters NestedStoredDatum
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono HoleFrame FlatTeleAcc
  SourceFramedReading SourceConstructorAnnotations SourceConstructorSizing ConstructorStageConditions
  RecordedConstructorChecks AbsoluteFieldChecks SourceFlatBlockAccessibility FlatBlockAccess
  NestedStoredFieldReading StoredIndexedFrame SourceNormalFieldTyping IndexedCtor StoredIndexedDatum
  NestedStoredFields SourceCandidateIndexFit AcceptedCtorReturn ConstructorGroupFacts ConstructorBatchFacts
  NestedStoredScopes BoundedTelescopeFrames BoundedBlockFrames StoredIndexedCarrier CurriedFormerInstall CurriedConstructorInstall
  NestedStoredValueFrames NestedStoredConstructorParams SourceModelExtension SpineModel FlatBlockValues CtorReturn CtorDataExtraction CheckedContainerRows GeneralBlockContainerNames
  StoredContainerCoverage StoredContainerGrowth BlockHoleFacts NestedStoredMetadata StoredCoverageTransport
  GeneralBlockUnits NullaryEtaMetadata SourceTableModel TemporarySyntaxScopes FormerLookupFacts GeneralConstructedFields.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredCoverage.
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
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Definition extension:SourceModelExtension.Holds env(em_cval old)env2(em_cval middle):=
  SourceModelExtension.trans _ _ _ _ _ _
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result))
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result)).
Lemma first_lookup:forall name cv caps,Env_find env2 name=Some(CIInd cv caps)->Env_find env1 name=Some(CIInd cv caps).
Proof. intros name cv caps found;exact(NullaryEtaMetadata.block_back _ _ _ _ _ _ found). Qed.
Lemma new_member:forall name cv caps,Env_find env2 name=Some(CIInd cv caps)->Env_find env name=None->
  exists m,m<StoredLfpDatum.members datum /\StoredLfpDatum.member datum m=name.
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
Theorem constructor_names:StoredContainerGrowth.ConstructorNames env->StoredContainerGrowth.ConstructorNames env2.
Proof.
  intros previous name former caps found;destruct(Env_find env name)as[ci|]eqn:oldFound.
  - pose proof(SourceModelExtension.lookup _ _ _ _ extension _ _ oldFound)as same.
    rewrite found in same;inversion same;subst ci.
    apply Forall_forall;intros n inside.
    destruct(proj1(Forall_forall _ _)(previous name former caps oldFound)n inside)as[entry lookup].
    exists entry;exact(SourceModelExtension.lookup _ _ _ _ extension _ _ lookup).
  - destruct(new_member name former caps found oldFound)as[m[bound member]].
    pose proof(NestedStoredMetadata.member_lookup C M H env old mode fuel decl rawp q out result m bound)as lookup.
    rewrite member,found in lookup;inversion lookup;subst former caps.
    rewrite GeneralBlockContainerNames.advertised;apply Forall_forall;intros n inside.
    apply in_map_iff in inside as[[ctor nf][<- inside]];apply In_nth_error in inside as[j selected].
    exists(CICtor ctor(ctxNumParams ctx)nf).
    exact(NestedStoredMetadata.constructor_lookup C M H env old mode fuel decl rawp q out result m _
      (NestedStoredMetadata.row C M H env old mode fuel decl rawp q out result m bound)j ctor nf selected).
Qed.
Theorem extend:forall previous,
  StoredContainerGrowth.ConstructorNames env->StoredCoverageTransport.AllFamilies env previous->StoredCoverageTransport.Metadata env previous->
  StoredContainerGrowth.ConstructorNames env2 /\
  StoredCoverageTransport.AllFamilies env2(previous++[datum]) /\StoredCoverageTransport.Metadata env2(previous++[datum]).
Proof.
  intros previous ctorNames families metadata.
  assert(lookup:forall n ci,Env_find env n=Some ci->Env_find env2 n=Some ci).
  { intros n ci found;exact(SourceModelExtension.lookup _ _ _ _ extension n ci found). }
  split;[exact(constructor_names ctorNames)|split].
  - apply(StoredCoverageTransport.extend_families V env env2 previous[datum]lookup families).
    intros name cv caps found absent nq;exists datum;split;[left;reflexivity|exact(new_member name cv caps found absent)].
  - apply(StoredCoverageTransport.extend_metadata V env env2 previous[datum]lookup ctorNames metadata).
    intros target find d[<-|impossible];[|contradiction].
    eapply NestedStoredMetadata.metadata with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Indices.
End NestedStoredCoverage.
Print Assumptions NestedStoredCoverage.extend.
