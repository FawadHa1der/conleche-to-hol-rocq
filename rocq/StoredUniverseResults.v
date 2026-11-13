(** True-carrier result vectors respect pointwise universe equality;
    the equality is on the original index list, before tuple encoding. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono
  StoredLfpDatum StoredLevelSyntax StoredUniverseReading StoredUniverseCarrier.
Import ListNotations.
Unset Implicit Arguments.
Module StoredUniverseResults.
Section Results.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredLevelSyntax.Holds datum.
Hypothesis values:forall n phi psi,(forall k,phi k=psi k)->StoredLfpDatum.frozenValues datum n phi=StoredLfpDatum.frozenValues datum n psi.
Theorem checked:forall phi psi,(forall n,phi n=psi n)->forall rho,
  StoredLfpDatum.ParameterSat C M H datum phi rho->StoredLfpDatum.ParameterSat C M H datum psi rho->forall c j fs,
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)phi
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum phi rho(StoredLfpDatum.carrier C M H datum phi rho))))
      (StoredLfpDatum.resultIndices datum phi c j)=
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho))))
      (StoredLfpDatum.resultIndices datum psi c j).
Proof.
  intros phi psi equal rho sat sat' c j fs.
  rewrite(StoredLevelSyntax.results datum phi psi(syntax phi psi equal)c j),
    (StoredUniverseReading.frame C M H datum syntax values phi psi equal rho).
  rewrite(StoredUniverseCarrier.candidate_frame C M H datum psi rho
    (StoredLfpDatum.carrier C M H datum phi rho)(StoredLfpDatum.carrier C M H datum psi rho)).
  - apply map_ext;intro e;apply(interp_phi_congr _ values);exact equal.
  - intros m bound;apply(StoredUniverseCarrier.carrier C M H datum cval clause syntax values phi psi equal rho sat sat' m).
    exact(Nat.lt_le_trans _ _ _ bound(StoredLfpDatum.members_first C M H datum cval clause)).
Qed.
End Results.
End StoredUniverseResults.
Print Assumptions StoredUniverseResults.checked.
