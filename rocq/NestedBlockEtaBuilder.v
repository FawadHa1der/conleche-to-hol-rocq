(** Every newly installed eta family has a constructed projected builder.
    Older builders transport into the same final model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  NestedPassFacts NestedConstructorConstruction NestedFinalReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  NestedConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceEtaValues SourceEtaInvariant NullaryValueEta
  NestedBlockEtaTargets NestedStructurePayload NestedConstructorReading SourceEtaRows SourceTelescopeExtension
  SourceStructureReconstruction FittedParameterEquality CtorReturn SourceComparisonValues SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceKnot NestedSemanticData NestedStageReadings.
From ConLeche Require Import SourceEtaBuilder NestedEtaFabrication AcceptedBlockMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module NestedBlockEtaBuilder.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Section Eta.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation indexRows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition old_installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.
Local Definition accepted:=NestedConstructorConstruction.accepted_run C M H env old mode fuel decl rawp q out result.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition current phi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode fuel verified.
Local Definition infer:=SourceServices.infer env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition sort:=SourceServices.sort env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition normal phi:=SourceKnot.whnf_sound env1 first phi(CoreKnot.pureKnot mode fuel)(current phi).
Local Definition equal:=SourceServices.defeq env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply NestedFinalReadings.names_unique with(decl:=decl);eassumption. Qed.
Theorem new_entry:forall T former caps,
  Env_find env1 T=Some(CIInd former caps)->In T(ctxNames ctx)->caps_eta caps=true->
  SourceEtaBuilder.At out(em_cval final)T former caps.
Proof.
  intros T former caps found inside eta.
  destruct(SourceEtaRows.member ops env env1 rawp p isRec cvs ctx holes ctors sortss block_run context_run unique groups_run
    T former caps found inside eta)as[m[ms[ctor[nf[sorts[member[formerRow[shapeRow[noIndices[ctorRow[indices[ctorName[params[fields checked]]]]]]]]]]]]]].
  destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result
    m[(ctor,nf)]ctorRow 0 ctor nf eq_refl)as[lookup assignment].
  assert(finalLookup:Env_find out(caps_etaCtor caps)=Some(CICtor ctor(ctxNumParams ctx)nf)).
  { rewrite ctorName;exact(SourceModelExtension.lookup _ _ _ _ final_growth _ _ lookup). }
  assert(levels:cv_lparams ctor=cv_lparams former).
  { rewrite(AcceptedBlockMetadata.former_levels ops env env1 sourceNp decl rawp p isRec cvs ctx holes
      shape block_run context_run m former formerRow).
    eapply NestedFinalReadings.levels with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
    apply in_concat;exists[(ctor,nf)];split;[exact(nth_error_In _ _ ctorRow)|left;reflexivity]. }
  exists ctor,(ctxNumParams ctx),nf;split;[exact finalLookup|split;[exact levels|]].
  exact(NestedEtaFabrication.reconstructed C M H env old mode fuel sourceNp decl rawp q out result final final_growth
    shape prior verified OccChoice TupleExt TreeMeta T former caps(caps_etaCtor caps)ctor(ctxNumParams ctx)nf
    found inside finalLookup eta eq_refl levels).
Qed.
Theorem installed:SourceEtaBuilder.Holds env(em_cval old)->SourceEtaBuilder.Holds out(em_cval final).
Proof.
  intro oldBuilders;apply(SourceEtaBuilder.extend env(em_cval old)out(em_cval final)
    (NestedConstructedFields.old_extension C M H env old mode fuel decl rawp q out result final final_growth)oldBuilders).
  intros T former caps found eta fresh.
  assert(firstLookup:Env_find env1 T=Some(CIInd former caps)).
  { eapply NestedBlockEtaTargets.first_former with(block:=decl).
    - exact(NestedConstructorConstruction.tail C M H env old mode fuel decl rawp q out result).
    - exact found. }
  apply new_entry;[exact firstLookup| |exact eta].
  destruct(in_dec Name_eq_dec T(ctxNames ctx))as[inside|outside];[exact inside|].
  pose proof(NestedBlockEtaTargets.old_former C M H env old mode fuel decl rawp q out result T outside)as equal.
  rewrite equal,fresh in firstLookup;discriminate.
Qed.
End Eta.
End NestedBlockEtaBuilder.
Print Assumptions NestedBlockEtaBuilder.installed.
