(** Conversion of new frame-hole occurrences to stored tuple occurrences.
    N2 makes invalid full-arity applications independent of both candidate
    tuples and enclosing frames. Such occurrences therefore need no
    retained support item in the container accessibility construction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple Access TupleTower HoleMono HoleFrame SpineModel TelescopeAgreement StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module StoredHoleSupport.
Section Support.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Local Abbreviation cv:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation env:=(StoredLfpDatum.frozenEnv datum).
Theorem fitting:forall psi rho X m xs,m<StoredLfpDatum.width datum->
  HoleMonotonicity.SpineFit cv env psi rho(StoredLfpDatum.indexFields datum m psi)xs->forall y,
  P.mem C y(SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs)<->
  Accessibility.InTup C M(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X
    (m,(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs,y)).
Proof.
  intros psi rho X m xs bound fit y;unfold StoredLfpDatum.holeValue.
  rewrite(MemberHoleFrames.holeFam_app C M H cv env psi _ rho xs _ fit).
  unfold Accessibility.InTup;cbn[fst snd];split.
  - intro member;split;[exact bound|split;[|exact member]].
    apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
  - tauto.
Qed.
Theorem invalid:forall psi rho rho' X Y m,
  m<StoredLfpDatum.width datum->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi rho)X->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi rho')Y->
  TelescopeAgreement.Equal C M H cv env psi rho rho'(StoredLfpDatum.indexFields datum m psi)->
  forall xs,length xs=length(StoredLfpDatum.indexFields datum m psi)->
  ~HoleMonotonicity.SpineFit cv env psi rho(StoredLfpDatum.indexFields datum m psi)xs->
  SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs=
  SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho' Y m)xs.
Proof.
  intros psi rho rho' X Y m bound typed typed' domains xs count nofit.
  unfold StoredLfpDatum.holeValue;rewrite <-(TelescopeAgreement.hole_family C M H cv env psi _ rho rho' domains).
  apply(MemberHoleFrames.holeFam_nofit C M H cv env psi);[| |exact count|exact nofit].
  - intros ys fit;apply(@IsTy_ne_pt V ST);apply(@IsTy_of_mem_typeU V ST(StoredLfpDatum.level datum psi)).
    apply(Families.strictU_subset_typeU C M H);eapply(Families.famSpace_app C M H);[exact(typed m bound)|].
    apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
  - intros ys fit;apply(@IsTy_ne_pt V ST);apply(@IsTy_of_mem_typeU V ST(StoredLfpDatum.level datum psi)).
    apply(Families.strictU_subset_typeU C M H);eapply(Families.famSpace_app C M H);[exact(typed' m bound)|].
    apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H).
    apply(TelescopeAgreement.fits C M H cv env psi _ rho rho' domains);exact fit.
Qed.
End Support.
End StoredHoleSupport.
Print Assumptions StoredHoleSupport.fitting.
Print Assumptions StoredHoleSupport.invalid.
