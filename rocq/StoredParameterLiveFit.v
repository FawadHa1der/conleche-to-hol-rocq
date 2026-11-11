(** Stored common-parameter satisfaction gives each installed member's
    actual raw parameter fit. Frozen and current parameter readings agree
    by the recorded raw source support. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono FittedSpine
  StoredLfpDatum StoredFormerSyntax StoredSyntaxDomains InductiveValueTransfer.
Import ListNotations.
Unset Implicit Arguments.
Module StoredParameterLiveFit.
Section Fit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem transfer:forall m psi rho xs,m<StoredLfpDatum.members datum->
  (HoleMonotonicity.SpineFit cval env psi rho(StoredLfpDatum.ownParams datum m psi)xs<->
   HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho(StoredLfpDatum.ownParams datum m psi)xs).
Proof.
  intros m psi rho xs bound;apply(InductiveValueTransfer.spineFit_transfer C M H cval(StoredLfpDatum.frozenValues datum)
    env(StoredLfpDatum.frozenEnv datum)psi psi);[|intro i;reflexivity].
  intros e inside r;apply(StoredSyntaxDomains.reading C M H env cval datum syntax m bound psi e);apply in_or_app;left;exact inside.
Qed.
Theorem satisfied:StoredLfpDatum.Clause C M H datum cval->forall m psi rho xs,
  m<StoredLfpDatum.members datum->length xs=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs rho)->
  HoleMonotonicity.SpineFit cval env psi rho(StoredLfpDatum.ownParams datum m psi)xs.
Proof.
  intros clause m psi rho xs bound count sat;apply(proj2(transfer m psi rho xs bound)).
  apply FittedSpine.fixed.
  - rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact count.
  - exact(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi _ sat).
Qed.
End Fit.
End StoredParameterLiveFit.
Print Assumptions StoredParameterLiveFit.satisfied.
