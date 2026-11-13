(** Actual stored index bounds justify projection even when the index
    universe is Prop: every fitted erased component is the proof point. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono
  StoredLfpDatum TupleTower TupleProjection.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexProjection.
Section Index.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma zero_prop:forall n(t:@TupleTowers.TeleS V n),TupleTowers.BoundS C M 0 t->TupleTowers.PropS C M t.
Proof.
  intros n t;induction t;intro bound;cbn[TupleTowers.BoundS TupleTowers.PropS]in *;[exact I|].
  split;[exact(proj1 bound)|intros x member;exact(H0 x(proj2 bound x member))].
Qed.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis stored:StoredLfpDatum.Clause C M H datum cval.
Theorem fitted:forall psi rho m xs,StoredLfpDatum.ParameterSat C M H datum psi rho->m<StoredLfpDatum.width datum->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)xs->
  TupleTowers.projList C M(length(StoredLfpDatum.indexFields datum m psi))
    (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)xs)=xs.
Proof.
  intros psi rho m xs parameters member fit.
  apply(TupleProjection.projList_tupW C M H _ _ (TupleTowers.teleOfFields C M H
    (StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho(StoredLfpDatum.indexFields datum m psi))).
  - intro zero;apply zero_prop;rewrite <-zero.
    exact(proj2(StoredLfpDatum.indices_graded C M H datum cval stored psi rho parameters m member)).
  - apply(TupleTowers.fitsS_fields C M H);exact fit.
Qed.
Theorem member:forall psi rho m t,StoredLfpDatum.ParameterSat C M H datum psi rho->m<StoredLfpDatum.width datum->
  P.mem C t(StoredLfpDatum.indices C M H datum psi rho m)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)(TupleTowers.projList C M(length(StoredLfpDatum.indexFields datum m psi))t) /\
  t=TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)
    (TupleTowers.projList C M(length(StoredLfpDatum.indexFields datum m psi))t).
Proof.
  intros psi rho m t parameters bounded inside.
  destruct(proj1(TupleTowers.towerSet_members C M H _ _ _ _)inside)as[xs[fit equal]].
  apply(TupleTowers.fitsS_fields C M H)in fit.
  rewrite equal,(fitted psi rho m xs parameters bounded fit);exact(conj fit eq_refl).
Qed.
End Index.
End StoredIndexProjection.
Print Assumptions StoredIndexProjection.member.
