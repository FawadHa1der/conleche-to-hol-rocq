(** Reached-group hole values in actual source row order. Point exclusion
    at positive payload levels includes all full-arity spines; valid ones
    read the member's own index universe and invalid ones use empty/point
    graph semantics. No constructor or tuple-membership oracle is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono HoleFrame SpineModel StoredLfpDatum StoredContainerGroup
  StoredGroupCoordinates StoredContainerOrder TelescopeAgreement NestedHoleRelation.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupValues.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Definition values psi grp rho X:=map(StoredLfpDatum.holeValue C M H datum psi rho X)(StoredGroupCoordinates.coordinates datum grp).
Theorem length_values:forall psi grp rho X,length(values psi grp rho X)=length grp.
Proof. intros;unfold values,StoredGroupCoordinates.coordinates;rewrite!length_map;reflexivity. Qed.
Theorem selected:forall psi grp rho X j p,nth_error grp j=Some p->
  nth_error(values psi grp rho X)j=Some(StoredLfpDatum.holeValue C M H datum psi rho X(StoredGroupCoordinates.index datum(fst p))).
Proof. intros;unfold values,StoredGroupCoordinates.coordinates;rewrite!nth_error_map,H0;reflexivity. Qed.
Theorem position:forall psi grp rho X base j p,nth_error grp j=Some p->
  HoleMonotonicity.consList(values psi grp rho X)base(length grp-1-j)=
  StoredLfpDatum.holeValue C M H datum psi rho X(StoredGroupCoordinates.index datum(fst p)).
Proof.
  intros psi grp rho X base j p found;rewrite <-(length_values psi grp rho X).
  apply NestedHoleRelation.cons_low;apply selected;exact found.
Qed.
Theorem point_free:forall psi rho X m,
  StoredLfpDatum.level datum psi<>0->m<StoredLfpDatum.width datum->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi rho)X->
  forall xs,length xs=length(StoredLfpDatum.indexFields datum m psi)->
  ~P.mem C(P.pt C M)(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs).
Proof.
  intros psi rho X m positive bound typed xs count member.
  destruct(MemberHoleFrames.holeFam_full C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    psi(StoredLfpDatum.indexFields datum m psi)rho xs
    (fun xs=>P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs))count)
    as[[fit equal]|[notfit[equal|equal]]];
    match type of equal with _ = ?rhs=>
      change(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs=rhs)in equal end;
    rewrite equal in member.
  - pose proof(Families.famSpace_app C M H(StoredLfpDatum.level datum psi)
      (StoredLfpDatum.indices C M H datum psi rho m)(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)
      (typed m bound))as fibre.
    assert(index:P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)
      (StoredLfpDatum.indices C M H datum psi rho m)).
    { apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit. }
    pose proof(fibre index)as strict;apply(Families.mem_strictU_pos C M H _ _ positive)in strict;exact(proj2(proj2 strict)member).
  - exact(P.not_mem_empty M H _ member).
  - exact(P.not_mem_self H _ member).
Qed.
End Values.
End StoredGroupValues.
Print Assumptions StoredGroupValues.position.
Print Assumptions StoredGroupValues.point_free.
