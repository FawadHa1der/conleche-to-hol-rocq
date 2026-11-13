(** The actual nested constructor assignments construct the persistent
    positive runtime shape companion for their identical stored datum. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FlatBlockAccess FormerCheckFacts
  AcceptedIndexBounds AcceptedMotiveRange CtorDataExtraction ConstructorBatchFacts
  NestedConstructorConstruction NestedFinalReadings NestedPassFacts SourceInstalledInvariant SourceInstalledResolution
  SourceProjectionTypes SourceLevelInstance SourceModelExtension FrozenConstructorApplications
  CurriedConstructorInstall DeclaredValueLevels SourceDeclaration ConstructorGroupFacts RestrictedIndexBounds CtorCheckFacts NestedDataRows SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceKnot NestedSemanticData NestedStageReadings.
From ConLeche Require Import NestedConstructorReading NestedConstructedFields SourceConstructorInjection
  SourceSpines OpenTyping IndexedCtor SpineModel SourceProjectionInvariant.
From ConLeche Require Import StoredConstructorRuntime StoredIndexedRuntime StoredLfpDatum StoredIndexedDatum
  NestedStoredDatum NestedStoredConstructorValue NestedStoredPresentation StoredPresentationVisibility Access HoleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredRuntime.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Reading.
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
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem constructed:StoredConstructorRuntime.Holds C M H datum out(em_cval final).
Proof.
  pose proof(NestedStoredPresentation.constructed C M H env old mode fuel sourceNp decl rawp q out result
    shape prior verified TupleExt OccChoice TreeMeta)as built.
  pose proof(StoredPresentationVisibility.transport_clause C M H envC out(em_cval middle)(em_cval final)
    final_growth datum(NestedStoredPresentation.visible C M H _ _ _ built)
      (NestedStoredPresentation.clause C M H _ _ _ built))as finalClause.
  intros c member j selected.
  destruct(NestedStoredConstructorValue.selected C M H env old mode fuel decl rawp q out result c j selected)
    as[cs[ctor[nf[row[item name]]]]].
  pose proof(proj1(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result
    c cs row j ctor nf item))as found.
  exists ctor,(ctxNumParams ctx),nf;split.
  - rewrite name;exact(SourceModelExtension.lookup _ _ _ _ final_growth _ _ found).
  - intros theta us ps fs psi rho index arity params fields slots positive satisfied indexMember value.
    assert(levels:cv_lparams ctor=ctxLps ctx).
    { apply(NestedFinalReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape ctor nf).
      apply in_concat;exists cs;split;[exact(nth_error_In _ _ row)|exact(nth_error_In _ _ item)]. }
    rewrite levels in arity.
    destruct(NestedConstructedFields.arities C M H env old mode fuel decl rawp q out result c cs row j ctor nf item)
      as[paramCount fieldCount].
    refine(StoredIndexedRuntime.application C M H datum(em_cval final)finalClause(fun _ _ _ _=>eq_refl)
      TupleExt TreeMeta out c j(ctxNumParams ctx)nf member theta us ps fs psi rho index
      params fields positive satisfied indexMember value env1 cval
      (UniverseCompare.substFn theta(ctxLps ctx)us)ctx
      (w(UniverseCompare.substFn theta(ctxLps ctx)us))(u(UniverseCompare.substFn theta(ctxLps ctx)us))
      ids data base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)paramCount fieldCount _).
    rewrite name;exact(NestedConstructorReading.head C M H env old mode fuel sourceNp decl rawp q out result
      final final_growth shape verified c cs member row j ctor nf item theta us arity).
Qed.
End Reading.
End NestedStoredRuntime.
Print Assumptions NestedStoredRuntime.constructed.
