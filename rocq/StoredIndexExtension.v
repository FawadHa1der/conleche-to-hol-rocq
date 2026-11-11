(** Stored clauses derive the prefix-extension property needed to rule
    out off-index hole values. Class index membership supplies its guard;
    pointwise universe agreement transports the exact tuple and index set. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax TupleTower HoleSpineLanding
  StoredLfpDatum StoredClassFamily StoredLevelSyntax StoredUniverseReading IndexSpineExtension.
Unset Implicit Arguments.
Module StoredIndexExtension.
Section Extension.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable datum:StoredLfpDatum.Data V.
Variable cval:Name->(Name->nat)->V.
Hypothesis stored:StoredLfpDatum.Clause C M H datum cval.
Theorem extends:forall psi rho m xs,StoredLfpDatum.ParameterSat C M H datum psi rho->m<StoredLfpDatum.width datum->
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)
    (StoredLfpDatum.indices C M H datum psi rho m)->
  HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)xs.
Proof.
  intros psi rho m xs parameters bound inside.
  exact(IndexSpineExtension.extends C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexFields datum m psi)rho(StoredLfpDatum.indexLevel datum m psi)xs
    (proj2(StoredLfpDatum.indices_graded C M H datum cval stored psi rho parameters m bound))inside).
Qed.
Theorem pointwise:forall phi psi rho m xs,
  StoredLevelSyntax.Holds datum->
  (forall n p q,(forall k,p k=q k)->StoredLfpDatum.frozenValues datum n p=StoredLfpDatum.frozenValues datum n q)->
  (forall n,phi n=psi n)->StoredLfpDatum.ParameterSat C M H datum psi rho->m<StoredLfpDatum.width datum->
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m phi)xs)
    (StoredLfpDatum.indices C M H datum phi rho m)->
  HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)xs.
Proof.
  intros phi psi rho m xs syntax values equal parameters bound inside.
  rewrite(StoredLevelSyntax.index_level datum phi psi(syntax phi psi equal)m),
    (StoredUniverseReading.indices C M H datum syntax values phi psi equal rho m)in inside.
  exact(extends psi rho m xs parameters bound inside).
Qed.
End Extension.
Section Class.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(datum:nat->StoredLfpDatum.Data V)(psi:nat->Name->nat)(frame:nat->nat->V)(member:nat->nat)(guard:nat->Prop).
Theorem class_extends:forall c xs cval,
  StoredLfpDatum.Clause C M H(datum c)cval->member c<StoredLfpDatum.width(datum c)->
  (guard c->StoredLfpDatum.ParameterSat C M H(datum c)(psi c)(frame c))->
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel(datum c)(member c)(psi c))xs)
    (StoredClassFamily.indices C M H datum psi frame member guard c)->
  guard c /\HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues(datum c))(StoredLfpDatum.frozenEnv(datum c))
    (psi c)(frame c)(StoredLfpDatum.indexFields(datum c)(member c)(psi c))xs.
Proof.
  intros c xs cval stored bound parameters inside.
  destruct(StoredClassFamily.index_member C M H datum psi frame member guard c _ inside)as[good actual].
  split;[exact good|exact(extends C M H(datum c)cval stored(psi c)(frame c)(member c)xs(parameters good)bound actual)].
Qed.
End Class.
End StoredIndexExtension.
Print Assumptions StoredIndexExtension.pointwise.
Print Assumptions StoredIndexExtension.class_extends.
