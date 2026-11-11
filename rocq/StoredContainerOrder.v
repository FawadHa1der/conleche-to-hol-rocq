(** ContLeaf/ContFrame: a stored LFP family's comparison determines both
    its graded named application and its full-arity hole order. Off-domain
    hole applications are handled extensionally by TelescopeFamilyOrder;
    they are not silently assumed to fit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower SpineModel HoleMono HoleFrame TelescopeAgreement TelescopeFamilyOrder
  StoredLfpDatum StoredFormerSignature StoredContainerLeaf.
Import ListNotations.
Unset Implicit Arguments.
Module StoredContainerOrder.
Section Order.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Local Abbreviation cv:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation env:=(StoredLfpDatum.frozenEnv datum).
Theorem holes:forall psi rho rho' X Y m,
  m<StoredLfpDatum.width datum->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi rho)X->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi rho')Y->
  TelescopeAgreement.Equal C M H cv env psi rho rho'(StoredLfpDatum.indexFields datum m psi)->
  Families.FamLe C M(StoredLfpDatum.indices C M H datum psi rho m)(X m)(Y m)->
  forall xs,length xs=length(StoredLfpDatum.indexFields datum m psi)->
  Families.Subset C
    (SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho X m)xs)
    (SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi rho' Y m)xs).
Proof.
  intros psi rho rho' X Y m bound typed typed' domains order.
  unfold StoredLfpDatum.holeValue;apply TelescopeFamilyOrder.full;[exact domains| | |].
  - intros xs fit;apply(@IsTy_ne_pt V ST);apply(@IsTy_of_mem_typeU V ST(StoredLfpDatum.level datum psi)).
    apply(Families.strictU_subset_typeU C M H);eapply(Families.famSpace_app C M H).
    + exact(typed m bound).
    + apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
  - intros xs fit;apply(@IsTy_ne_pt V ST);apply(@IsTy_of_mem_typeU V ST(StoredLfpDatum.level datum psi)).
    apply(Families.strictU_subset_typeU C M H);eapply(Families.famSpace_app C M H).
    + exact(typed' m bound).
    + apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H).
      apply(TelescopeAgreement.fits C M H cv env psi _ rho rho' domains);exact fit.
  - intros xs fit;apply order;apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
Qed.
Variables(acval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum acval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum acval.
Theorem leaf:forall m,m<StoredLfpDatum.members datum->forall psi rho rho' ps ps' is,
  length ps=length(StoredLfpDatum.params datum psi)->
  length ps'=length(StoredLfpDatum.params datum psi)->
  length is=length(StoredLfpDatum.indexFields datum m psi)->
  SpineModel.Slots(acval(StoredLfpDatum.member datum m)psi)(ps++is)->
  SpineModel.Slots(acval(StoredLfpDatum.member datum m)psi)(ps'++is)->
  IsTy(SpineModel.apps(acval(StoredLfpDatum.member datum m)psi)(ps++is))->
  IsTy(SpineModel.apps(acval(StoredLfpDatum.member datum m)psi)(ps'++is))->
  Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps rho)m)
    (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps rho)m)
    (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps' rho')m)->
  Families.Subset C
    (SpineModel.apps(acval(StoredLfpDatum.member datum m)psi)(ps++is))
    (SpineModel.apps(acval(StoredLfpDatum.member datum m)psi)(ps'++is)).
Proof.
  intros m bound psi rho rho' ps ps' is count count' indices slots slots' typed typed' order.
  destruct(StoredContainerLeaf.key_leaf C M H datum acval clause signature m bound psi rho ps is count indices slots typed)
    as[sat[fit[index equal]]].
  destruct(StoredContainerLeaf.key_leaf C M H datum acval clause signature m bound psi rho' ps' is count' indices slots' typed')
    as[sat'[fit'[index' equal']]].
  change(SpineModel.apps(acval(StoredLfpDatum.member datum m)psi)(ps++is)=
    P.app C M(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps rho)m)
      (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is))in equal.
  change(SpineModel.apps(acval(StoredLfpDatum.member datum m)psi)(ps'++is)=
    P.app C M(StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps' rho')m)
      (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is))in equal'.
  rewrite equal,equal';exact(order _ index).
Qed.
End Order.
End StoredContainerOrder.
Print Assumptions StoredContainerOrder.holes.
Print Assumptions StoredContainerOrder.leaf.
