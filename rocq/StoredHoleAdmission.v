(** New group holes satisfy the full fitted-or-below admission clause.
    Checked progressive domain equality handles both valid and invalid
    full-arity applications without an index-fit assumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono HoleFrame SpineModel Tuple TupleTower TelescopeAgreement StoredLfpDatum StoredHoleSupport NestedRec.
Import ListNotations.
Unset Implicit Arguments.
Module StoredHoleAdmission.
Section Admission.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Theorem checked:forall psi rho actual X b G m xs,
  m<StoredLfpDatum.width datum->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho actual(StoredLfpDatum.indexFields datum m psi)->
  length xs=length(StoredLfpDatum.indexFields datum m psi)->forall y,
  P.mem C y(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs)->
  (HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi actual(StoredLfpDatum.indexFields datum m psi)xs->
    NestedRecursion.addOwn C M G b(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi actual)X b m
      (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)y) /\
  (~HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi actual(StoredLfpDatum.indexFields datum m psi)xs->
    P.mem C y(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi actual(StoredLfpDatum.carrier C M H datum psi actual)m)xs)).
Proof.
  intros psi rho actual X b G m xs bound typed domains count y element;split.
  - intro fitting;right;split;[reflexivity|split;[exact bound|split]].
    + apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fitting.
    + assert(fit:HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho(StoredLfpDatum.indexFields datum m psi)xs).
      { apply(proj2(TelescopeAgreement.fits C M H _ _ _ _ _ _ domains xs));exact fitting. }
      pose proof(MemberHoleFrames.holeFam_app C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
        (StoredLfpDatum.indexFields datum m psi)rho xs(fun vs=>P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)vs))fit)as reading.
      exact(eq_rect _ (P.mem C y)element _ reading).
  - intro notfit;pose proof(StoredHoleSupport.invalid C M H datum psi rho actual X(StoredLfpDatum.carrier C M H datum psi actual)m
      bound typed(Tuples.lfpTuple_mem C M H _ _ _ _)domains xs count
      ltac:(intro fitting;apply notfit;apply(proj1(TelescopeAgreement.fits C M H _ _ _ _ _ _ domains xs));exact fitting))as reading.
    exact(eq_rect _ (P.mem C y)element _ reading).
Qed.
End Admission.
End StoredHoleAdmission.
Print Assumptions StoredHoleAdmission.checked.
