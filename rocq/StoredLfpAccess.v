(** The recorded source hole-fit accessibility derives the operator's
    accessibility, monotonicity and small closed tuple. No such operator
    laws are additional fields of the installed presentation. The only
    extra metatheory for closure is the already explicit TupleExt and
    TreeMeta used by primitive-derived Accessibility.AccW_closed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax StoredLfpDatum.
Unset Implicit Arguments.
Module StoredLfpAccess.
Module D:=StoredLfpDatum.
Section Laws.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable datum:D.Data V.
Variable acval:Name->(Name->nat)->V.
Hypothesis clause:D.Clause C M H datum acval.
Theorem accessible:forall psi rho,D.ParameterSat C M H datum psi rho->
  Accessibility.AccW C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof.
  intros psi rho hs.
  destruct(D.fit_accessible C M H datum acval clause psi rho hs)as[bound[hb ha]].
  exists bound;split;[exact hb|].
  intros X hX c hc t ht x hx.
  destruct(proj1(D.fibre C M H datum acval clause psi rho hs X hX c hc t ht x)hx)as[j[fs[hfit he]]].
  destruct(ha X hX c hc t j fs hfit)as[B[g[hB[hg hkeep]]]].
  exists B,g;split;[exact hB|split;[exact hg|]].
  intros X' hX' hsupport;apply(proj2(D.fibre C M H datum acval clause psi rho hs X' hX' c hc t ht x)).
  exists j,fs;split;[exact(hkeep X' hX' hsupport)|exact he].
Qed.
Theorem monotone:forall psi rho,D.ParameterSat C M H datum psi rho->
  Tuples.MonoTuple C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof. intros psi rho hs;apply(Accessibility.AccW_mono C M);exact(accessible psi rho hs). Qed.
Theorem fits_monotone:forall psi rho bound,D.FitAcc C M H datum psi rho bound->forall X Y,
  Tuples.InTupleSpace C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)X->
  Tuples.InTupleSpace C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)Y->
  Tuples.TupleLe C M(D.width datum)(D.indices C M H datum psi rho)X Y->
  forall c,c<D.width datum->forall t j fs,D.Fits C M H datum psi rho X t c j fs->D.Fits C M H datum psi rho Y t c j fs.
Proof.
  intros psi rho bound ha X Y hx hy hle c hc t j fs hfit.
  destruct(ha X hx c hc t j fs hfit)as[B[g[hB[hg hkeep]]]].
  apply(hkeep Y hy);intros b hb;destruct(hg b hb)as[hclass[hidx hval]].
  split;[exact hclass|split;[exact hidx|exact(hle _ hclass _ hidx _ hval)]].
Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem closed:forall psi rho,D.ParameterSat C M H datum psi rho->exists L,
  Tuples.IsClosedTuple C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)(D.operator datum psi rho)L.
Proof.
  intros psi rho hs;apply(Accessibility.AccW_closed C M H TupleExt TreeMeta).
  - exact(accessible psi rho hs).
  - exact(D.maps C M H datum acval clause psi rho hs).
Qed.
Theorem induction:forall psi rho,D.ParameterSat C M H datum psi rho->forall Q:nat->V->V->Prop,
  (forall c,c<D.width datum->forall t,P.mem C t(D.indices C M H datum psi rho c)->forall j fs,
    D.Fits C M H datum psi rho
      (Tuples.sepTuple C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)(D.operator datum psi rho)Q)t c j fs->
    Q c t(D.injection datum psi c j fs))->
  forall c,c<D.width datum->forall t,P.mem C t(D.indices C M H datum psi rho c)->forall x,
    P.mem C x(P.app C M(D.carrier C M H datum psi rho c)t)->Q c t x.
Proof.
  intros psi rho hs Q step.
  apply(Tuples.lfpTuple_induction C M H _ _ _ _(closed psi rho hs)(monotone psi rho hs)(D.maps C M H datum acval clause psi rho hs)Q).
  intros c hc t ht x hx.
  destruct(proj1(D.fibre C M H datum acval clause psi rho hs _ (Tuples.sepTuple_mem C M H _ _ _ _ Q)c hc t ht x)hx)
    as[j[fs[hfit he]]];rewrite he;exact(step c hc t ht j fs hfit).
Qed.
End Laws.
End StoredLfpAccess.
Print Assumptions StoredLfpAccess.closed.
Print Assumptions StoredLfpAccess.induction.
