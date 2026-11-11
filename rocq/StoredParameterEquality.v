(** Per-component conditional equality determines a fitted parameter
    spine, including proof-valued parameters. The shared domain's grading
    comes from the actual recorded former signature, not nonpointness of
    the container result or injectivity of semantic Pi values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts HoleMono
  SourceComparisonValues StoredLfpDatum StoredFormerSignature StoredContainerLeaf FittedSpine.
Import ListNotations.
Unset Implicit Arguments.
Module StoredParameterEquality.
Section Telescope.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem spine:forall fs tail rho xs ys,
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fs tail)->
  HoleMonotonicity.SpineFit cval env phi rho fs xs->HoleMonotonicity.SpineFit cval env phi rho fs ys->
  Forall2 SourceComparisonValues.WeakEq xs ys->xs=ys.
Proof.
  induction fs as[|f fs ih];intros tail rho[|x xs][|y ys]typed left right compared;
    cbn[HoleMonotonicity.SpineFit]in left,right;try contradiction;[reflexivity|].
  destruct left as[xmem xsfit],right as[ymem ysfit].
  cbn[InductiveBlocks.mkPis WellDenoted]in typed;destruct typed as[denoted[domain[rest rest_type]]].
  inversion compared as[|a b aa bb equal remaining];subst.
  assert(x=y)by(exact(IsTy_eq_of_ne_pt domain xmem ymem equal));subst y.
  f_equal;exact(ih tail(push x rho)xs ys(rest x xmem)xsfit ysfit remaining).
Qed.
End Telescope.
Section Stored.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Theorem parameters:forall m psi rho xs ys,m<StoredLfpDatum.members datum->
  length xs=length(StoredLfpDatum.params datum psi)->length ys=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs rho)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ys rho)->
  Forall2 SourceComparisonValues.WeakEq xs ys->xs=ys.
Proof.
  intros m psi rho xs ys bound nx ny satx saty compared.
  pose proof(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi _ satx)as ownx.
  pose proof(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi _ saty)as owny.
  pose proof(FittedSpine.fixed(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    _ xs rho ltac:(rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound psi);exact nx)ownx)as fitx.
  pose proof(FittedSpine.fixed(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    _ ys rho ltac:(rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound psi);exact ny)owny)as fity.
  destruct(signature m bound psi rho)as[tail[typed member]];rewrite StoredContainerLeaf.mkPis_append in typed.
  exact(spine(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi _ _ rho xs ys typed fitx fity compared).
Qed.
End Stored.
End StoredParameterEquality.
Print Assumptions StoredParameterEquality.parameters.
