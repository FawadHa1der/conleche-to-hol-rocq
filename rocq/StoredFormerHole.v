(** A stored former at fitted parameters equals its actual curried
    carrier hole, including applications outside the index telescope.
    Its named signature and fitted leaf law derive this equality by eta. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono SpineModel FittedSpine StoredLfpDatum StoredFormerSignature StoredContainerLeaf HoleTelescopeEta.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFormerHole.
Section Former.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Theorem applied:forall m psi base ps,m<StoredLfpDatum.members datum->
  length ps=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  SpineModel.apps(cval(StoredLfpDatum.member datum m)psi)ps=
    StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))m.
Proof.
  intros m psi base ps bound count sat.
  destruct(signature m bound psi base)as[tail[typed member]].
  rewrite StoredContainerLeaf.mkPis_append in typed,member.
  assert(ownfit:HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi base
    (StoredLfpDatum.ownParams datum m psi)ps).
  { apply FittedSpine.fixed;[rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact count|].
    exact(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi _ sat). }
  destruct(HoleTelescopeEta.prefix C M H _ _ _ _ _ _ _ _ typed member ownfit)as[remaining fitted].
  apply(HoleTelescopeEta.value C M H _ _ _ _ tail _ _ _ remaining fitted).
  intros is fit;rewrite <-SpineModel.apps_append.
  apply(StoredLfpDatum.leaf C M H datum cval clause m bound psi base ps is);[apply FittedSpine.fixed;assumption|exact fit].
Qed.
End Former.
End StoredFormerHole.
Print Assumptions StoredFormerHole.applied.
