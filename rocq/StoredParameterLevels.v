(** Parameter satisfaction at a fitted finite frame is preserved by
    pointwise universe agreement. The stored former signature supplies
    the target telescope's grading, including proof-valued parameters. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono
  StoredLfpDatum StoredFormerSignature StoredParameterFit StoredLevelSyntax StoredUniverseReading FittedSpine.
Unset Implicit Arguments.
Module StoredParameterLevels.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredLevelSyntax.Holds datum.
Hypothesis values:forall n phi psi,(forall p,phi p=psi p)->
  StoredLfpDatum.frozenValues datum n phi=StoredLfpDatum.frozenValues datum n psi.
Theorem checked:forall m phi psi xs base,m<StoredLfpDatum.members datum->
  (forall n,phi n=psi n)->length xs=length(StoredLfpDatum.params datum phi)->
  StoredLfpDatum.ParameterSat C M H datum phi(HoleMonotonicity.consList xs base)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs base).
Proof.
  intros m phi psi xs base bound equal count satisfied.
  pose proof(StoredLfpDatum.parameter_sat C M H datum cval clause m bound phi _ satisfied)as own.
  pose proof(FittedSpine.fixed(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)phi
    _ xs base ltac:(rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound phi);exact count)own)as fit.
  apply(StoredParameterFit.own_fitted C M H cval datum clause signature m psi base xs bound).
  rewrite <-(StoredLevelSyntax.own_parameters datum phi psi(syntax phi psi equal)m).
  exact(proj1(StoredUniverseReading.spine C M H datum values phi psi equal _ base xs)fit).
Qed.
End Parameters.
End StoredParameterLevels.
Print Assumptions StoredParameterLevels.checked.
