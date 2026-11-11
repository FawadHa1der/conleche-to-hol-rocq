(** Elements of actual stored carrier holes force fitting index arguments.
    Tuple membership supplies continuations even for proof-level indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono SpineModel StoredLfpDatum StoredFormerSignature
  StoredFormerHole HoleSpineLanding IndexSpineExtension.
Import ListNotations.
Unset Implicit Arguments.
Module StoredHoleLanding.
Section Landing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Theorem extended:forall psi rho X m xs,
  m<StoredLfpDatum.width datum->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X->
  length xs=length(StoredLfpDatum.indexFields datum m psi)->
  HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho(StoredLfpDatum.indexFields datum m psi)xs->forall y,
  P.mem C y(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho(StoredLfpDatum.indexFields datum m psi)xs /\
  P.mem C y(P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)).
Proof.
  intros psi rho X m xs bound typed count extends y inside.
  apply(HoleSpineLanding.member C M H (StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexFields datum m psi)rho xs(fun vs=>P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)vs))count);[|exact inside].
  apply(HoleSpineLanding.nonpoint C M H);[|exact count|].
  - intros ws fit;apply(@IsTy_ne_pt V ST);apply(@IsTy_of_mem_typeU V ST(StoredLfpDatum.level datum psi)).
    apply(Families.strictU_subset_typeU C M H);eapply(Families.famSpace_app C M H);[exact(typed m bound)|].
    apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
  - exact extends.
Qed.
Theorem hole:forall psi rho X m xs,
  StoredLfpDatum.ParameterSat C M H datum psi rho->m<StoredLfpDatum.width datum->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X->
  length xs=length(StoredLfpDatum.indexFields datum m psi)->
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)(StoredLfpDatum.indices C M H datum psi rho m)->forall y,
  P.mem C y(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho(StoredLfpDatum.indexFields datum m psi)xs /\
  P.mem C y(P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)).
Proof.
  intros psi rho X m xs sat bound typed count index y inside.
  apply(HoleSpineLanding.member C M H (StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexFields datum m psi)rho xs(fun vs=>P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)vs))count);[|exact inside].
  apply(HoleSpineLanding.nonpoint C M H);[|exact count|].
  - intros ws fit;apply(@IsTy_ne_pt V ST);apply(@IsTy_of_mem_typeU V ST(StoredLfpDatum.level datum psi)).
    apply(Families.strictU_subset_typeU C M H);eapply(Families.famSpace_app C M H);[exact(typed m bound)|].
    apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
  - apply(IndexSpineExtension.extends C M H _ _ _ _ _ (StoredLfpDatum.indexLevel datum m psi));[|exact index].
    exact(proj2(StoredLfpDatum.indices_graded C M H datum cval clause psi rho sat m bound)).
Qed.
Theorem former:forall(signature:StoredFormerSignature.Holds C M H datum cval)m psi base ps xs,
  m<StoredLfpDatum.members datum->length ps=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  length xs=length(StoredLfpDatum.indexFields datum m psi)->
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)
    (StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base)m)->forall y,
  P.mem C y(SpineModel.apps(cval(StoredLfpDatum.member datum m)psi)(ps++xs))->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList ps base)(StoredLfpDatum.indexFields datum m psi)xs /\
  P.mem C y(P.app C M(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)m)
    (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)).
Proof.
  intros signature m psi base ps xs bound count sat size index y inside.
  assert(readall:SpineModel.apps(cval(StoredLfpDatum.member datum m)psi)(ps++xs)=
    SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))m)xs).
  { rewrite SpineModel.apps_append;exact(f_equal(fun f=>SpineModel.apps f xs)
      (StoredFormerHole.applied C M H datum cval clause signature m psi base ps bound count sat)). }
  apply(hole psi _ _ m xs sat (Nat.lt_le_trans _ _ _ bound(StoredLfpDatum.members_first C M H datum cval clause))
    (Tuples.lfpTuple_mem C M H _ _ _ _)size index y);exact(eq_rect _ (P.mem C y)inside _ readall).
Qed.
End Landing.
End StoredHoleLanding.
Print Assumptions StoredHoleLanding.hole.
Print Assumptions StoredHoleLanding.former.
