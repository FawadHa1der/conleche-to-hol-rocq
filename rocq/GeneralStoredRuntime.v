(** The existing flat construction also supplies the same concrete
    runtime constructor companion, preserving its unchanged final model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FlatBlockAccess FormerCheckFacts
  AcceptedIndexBounds AcceptedMotiveRange CtorDataExtraction ConstructorBatchFacts
  GeneralBlockConstruction GeneralBlockReadings SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution
  SourceProjectionTypes SourceLevelInstance SourceModelExtension FrozenConstructorApplications
  CurriedConstructorInstall DeclaredValueLevels SourceDeclaration ConstructorGroupFacts RestrictedIndexBounds CtorCheckFacts.
From ConLeche Require Import GeneralBlockConstructorReading GeneralStoredDatum GeneralStoredClause GeneralStoredConstructorValue
  GeneralConstructedFields StoredConstructorRuntime StoredIndexedRuntime StoredIndexedDatum StoredLfpDatum Access HoleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredRuntime.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem constructed:StoredConstructorRuntime.Holds C M H datum out(em_cval final).
Proof.
  assert(finalClause:StoredLfpDatum.Clause C M H datum(em_cval final)).
  { eapply GeneralStoredClause.clause with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  intros c member j selected.
  destruct(GeneralStoredConstructorValue.selected C M H env old mode fuel rawp q out result c j selected)
    as[cs[ctor[nf[row[item name]]]]].
  pose proof(proj1(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result
    c cs row j ctor nf item))as found.
  exists ctor,(ctxNumParams ctx),nf;split.
  - rewrite name;exact(SourceModelExtension.lookup _ _ _ _
      (GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)_ _ found).
  - intros theta us ps fs psi rho index arity params fields slots positive satisfied indexMember value.
    assert(levels:cv_lparams ctor=ctxLps ctx).
    { apply(GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape ctor nf).
      apply in_concat;exists cs;split;[exact(nth_error_In _ _ row)|exact(nth_error_In _ _ item)]. }
    rewrite levels in arity.
    destruct(GeneralConstructedFields.arities C M H env old ops rawp q out result c cs row j ctor nf item)
      as[paramCount fieldCount].
    refine(StoredIndexedRuntime.application C M H datum(em_cval final)finalClause(fun _ _ _ _=>eq_refl)
      TupleExt TreeMeta out c j(ctxNumParams ctx)nf member theta us ps fs psi rho index
      params fields positive satisfied indexMember value env1 cval
      (UniverseCompare.substFn theta(ctxLps ctx)us)ctx
      (w(UniverseCompare.substFn theta(ctxLps ctx)us))(u(UniverseCompare.substFn theta(ctxLps ctx)us))
      ids data base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)paramCount fieldCount _).
    rewrite name;eapply GeneralBlockConstructorReading.head with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
End Reading.
End GeneralStoredRuntime.
Print Assumptions GeneralStoredRuntime.constructed.
