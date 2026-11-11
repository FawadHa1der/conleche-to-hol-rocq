(** Runtime constructor heads read the frozen constructed assignments at
    the actual universe instance, through final recursor/table installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FlatBlockAccess FormerCheckFacts
  AcceptedIndexBounds AcceptedMotiveRange CtorDataExtraction ConstructorBatchFacts
  GeneralBlockConstruction GeneralBlockReadings SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution
  SourceProjectionTypes SourceLevelInstance SourceModelExtension FrozenConstructorApplications
  CurriedConstructorInstall DeclaredValueLevels SourceDeclaration ConstructorGroupFacts RestrictedIndexBounds CtorCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockConstructorReading.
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
Lemma constructor_declared:forall m cs,m<k->nth_error ctors m=Some cs->forall j cv nf,
  nth_error cs j=Some(cv,nf)->
  DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros m cs hm hcs j cv nf hj.
  assert(declared:DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m)).
  { eapply GeneralBlockReadings.declared with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  destruct declared as[hp hi hf hr].
  constructor;[|exact hi|exact hf|exact hr].
  assert(hin:In(cv,nf)(concat ctors)).
  { apply in_concat;exists cs;split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hj)]. }
  assert(hgroup:checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)(nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,nth m sortss[])).
  { eapply GeneralBlockReadings.ctor_runs;eassumption. }
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgroup)j cv nf hj)
    as[sorts[hsorts hctor]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor)as hs.
  pose proof(proj1(SourceDeclaration.checked_scope _ _ _
    (proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor)))))as defined.
  rewrite(GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape cv nf hin)in defined.
  exact(proj1(RestrictedIndexBounds.strip_defined _ _ _ _ hs _ defined)).
Qed.
Theorem head:forall m cs,m<k->nth_error ctors m=Some cs->forall j cv nf,
  nth_error cs j=Some(cv,nf)->forall phi us,length us=length(ctxLps ctx)->
  SourceProjectionTypes.head(em_cval final)out phi(cv_name cv)us=
  let psi:=UniverseCompare.substFn phi(ctxLps ctx)us in
  CurriedConstructorInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Proof.
  intros m cs hm hcs j cv nf hj phi us hu.
  destruct(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result m cs hcs j cv nf hj)
    as[hlookup assigned].
  pose proof(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)as ext.
  pose proof(SourceModelExtension.lookup _ _ _ _ ext _ _ hlookup)as hfinal.
  assert(hin:In(cv,nf)(concat ctors)).
  { apply in_concat;exists cs;split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hj)]. }
  assert(hl:cv_lparams cv=ctxLps ctx).
  { eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m cs hcs)as hgroup.
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ hgroup j(cv,nf)hj)as[recorded[d[ho[hd hmatch]]]].
  change(nth_error(data m)j=Some d)in hd.
  assert(hjBound:j<length(data m))by(apply nth_error_Some;rewrite hd;discriminate).
  unfold SourceProjectionTypes.head.
  rewrite(SourceLevelInstance.constant(em_cval final)out(em_cval_congr final)(cv_name cv)_ hfinal _ hl us phi _ hu).
  refine(FrozenConstructorApplications.constant_read C M H cval(em_cval final)env1 out ctx isorts ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j(cv_name cv)(CICtor cv(ctxNumParams ctx)nf)
    hm hjBound(em_cval_congr first)(constructor_declared m cs hm hcs j cv nf hj)_ _ hfinal hl _ _ _).
  - eapply GeneralBlockReadings.sort_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - intros r hr;eapply GeneralBlockReadings.indices_declared;eassumption.
  - intro psi;rewrite(SourceModelExtension.leaf _ _ _ _ ext _ _ hlookup psi);exact(assigned psi).
Qed.
End Reading.
End GeneralBlockConstructorReading.
Print Assumptions GeneralBlockConstructorReading.head.
