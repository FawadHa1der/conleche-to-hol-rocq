(** A named former with fitted actual parameters has the recorded fibre
    on each fitted index spine. This uses only the installed leaf clause;
    no equality of higher-order functions is needed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  OpenTyping HoleMono SpineModel SourceSpines NestedSubstitutionReading FittedSpine TupleTower
  StoredLfpDatum StoredFormerLevels SourceLevelInstance.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNamedFittedLeaf.
Import OpenTyping.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Theorem reading:forall m cv caps phi us ds dep rho base,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  length us=length(cv_lparams cv)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi dep rho ds in
  length ds=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->forall is,
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList ps base)(StoredLfpDatum.indexFields datum m psi)is->
  SpineModel.apps(interp cval env phi rho(readAt dep(mkAppN(EConst(StoredLfpDatum.member datum m)us)ds)))is=
    P.app C M(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)m)
      (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is).
Proof.
  intros m cv caps phi us ds dep rho base bound found arity psi ps count sat is fit.
  rewrite SourceSpines.reading,SpineModel.interp_apps;cbn[readAt closeN interp];rewrite found;cbn[toConstantVal].
  assert(head:cval(StoredLfpDatum.member datum m)(Level_substFn phi(cv_lparams cv)us)=cval(StoredLfpDatum.member datum m)psi).
  { etransitivity;[apply(@em_cval_congr V ST env model);exact(SourceLevelInstance.restricted _ _ _ arity)|].
    exact(StoredFormerLevels.named env cval datum levels m cv caps bound found psi). }
  rewrite head,map_map,<-SpineModel.apps_append.
  apply(StoredLfpDatum.leaf C M H datum cval clause m bound psi base ps is);[|exact fit].
  apply FittedSpine.fixed;[unfold ps,NestedSubstitutionReading.readValues;rewrite length_map;exact count|exact sat].
Qed.
End Leaf.
End StoredNamedFittedLeaf.
Print Assumptions StoredNamedFittedLeaf.reading.
