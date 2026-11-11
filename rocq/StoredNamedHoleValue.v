(** The actual named former at fitted parameters equals the full curried carrier hole. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  OpenTyping HoleMono SpineModel SourceSpines NestedSubstitutionReading FittedSpine TupleTower
  StoredLfpDatum StoredFormerLevels SourceLevelInstance StoredFormerSignature StoredFormerHole.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNamedHoleValue.
Import OpenTyping.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Theorem reading:forall m cv caps phi us ds dep rho base,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  length us=length(cv_lparams cv)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi dep rho ds in
  length ds=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  interp cval env phi rho(readAt dep(mkAppN(EConst(StoredLfpDatum.member datum m)us)ds))=
    StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))m.
Proof.
  intros m cv caps phi us ds dep rho base bound found arity psi ps count sat.
  rewrite SourceSpines.reading,SpineModel.interp_apps;cbn[readAt closeN interp];rewrite found;cbn[toConstantVal].
  assert(head:cval(StoredLfpDatum.member datum m)(Level_substFn phi(cv_lparams cv)us)=cval(StoredLfpDatum.member datum m)psi).
  { etransitivity;[apply(@em_cval_congr V ST env model);exact(SourceLevelInstance.restricted _ _ _ arity)|].
    exact(StoredFormerLevels.named env cval datum levels m cv caps bound found psi). }
  rewrite head,map_map.
  apply(StoredFormerHole.applied C M H datum cval clause signature m psi base ps bound);[|exact sat].
  unfold ps,NestedSubstitutionReading.readValues;rewrite length_map;exact count.
Qed.
End Leaf.
End StoredNamedHoleValue.
Print Assumptions StoredNamedHoleValue.reading.
