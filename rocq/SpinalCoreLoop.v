(** Exact pure mirror of the cached tail-recursive head-normalization loop.
    Its independent step budget and bulk spine optimization are proved to
    reproduce the original nested core at some finite recursion fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot ResultRefinement
  ReductionRefinement CoreFuelMonotonicity SpinalReduction SpinalReductionSound.
Import ListNotations.
Unset Implicit Arguments.
Module SpinalCoreLoop.
Import BlockInstallation CoreReduction CoreKnot ResultRefinement SpinalReduction SpinalReductionSound.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Definition scrutinee r env(cheap:bool)d e:=if cheap then whnfCore r true env d e else whnf r env d e.
Definition step mode r env cheap d e:Result Step:=match e with
  |ESort _|EFVar _ _|EForall _ _|ELam _ _|EConst _ _|ELit _=>ret(Done e)
  |EApp _ _=>v<-whnfCore r cheap env d(getAppFn e);;
    whnfAppStep mode r env d v(getAppArgs e)
  |EProj sn i pe=>c<-scrutinee r env cheap d pe;;
    red<-reduceProjCore mode r env d sn i c;;
    ret(match red with Some e'=>Continue e'|None=>Done e end)
  |ELet _ v b=>ret(Continue(instantiate1 b v 0))
  |EBVar _=>fail Unsupported CoreReductionUnsupported end.
Fixpoint loop mode r env cheap d budget e:Result Expr:=match budget with
  |0=>fail Internal CoreWhnfLoopFuel
  |S budget=>s<-step mode r env cheap d e;;run(loop mode r env cheap d budget)s end.
Lemma scrutinee_mono:forall mode f g env cheap d e c,f<=g ->
  scrutinee(pureKnot mode f)env cheap d e=ret c ->scrutinee(pureKnot mode g)env cheap d e=ret c.
Proof.
  intros mode f g env[]d e c h hr.
  - exact(core_refines _ _(CoreFuelMonotonicity.all_slots f g h mode)true env d e c hr).
  - exact(normal_refines _ _(CoreFuelMonotonicity.all_slots f g h mode)env d e c hr).
Qed.
Lemma projection_reproduced:forall mode fuel env cheap d sn i pe c red k v,
  ContinuationSound mode env cheap d k ->scrutinee(pureKnot mode fuel)env cheap d pe=ret c ->
  reduceProjCore mode(pureKnot mode fuel)env d sn i c=ret red ->
  run k(match red with Some e'=>Continue e'|None=>Done(EProj sn i pe)end)=ret v ->
  exists f,atCore mode f env cheap d(EProj sn i pe)=ret v.
Proof.
  intros mode fuel env cheap d sn i pe c red k v hk hc hp hr;destruct red as[e'|].
  - destruct(hk e' v hr)as[f hf];exists(S(Nat.max fuel f)).
    change(whnfCoreBody mode(pureKnot mode(Nat.max fuel f))env cheap d(EProj sn i pe)=ret v).
    cbn[whnfCoreBody].
    pose proof(scrutinee_mono mode fuel(Nat.max fuel f)env cheap d pe c(Nat.le_max_l fuel f)hc)as hc';unfold scrutinee in hc';rewrite hc';cbn[bind ret].
    rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fuel(Nat.max fuel f)(Nat.le_max_l fuel f)mode)mode env d sn i c(Some e')hp);cbn[bind ret].
    exact(core_mono mode f(Nat.max fuel f)env cheap d e' v(Nat.le_max_r fuel f)hf).
  - inversion hr;subst;exists(S fuel).
    change(whnfCoreBody mode(pureKnot mode fuel)env cheap d(EProj sn i pe)=ret(EProj sn i pe)).
    cbn[whnfCoreBody];unfold scrutinee in hc;rewrite hc;cbn[bind ret];rewrite hp;reflexivity.
Qed.
Theorem step_reproduced:forall mode fuel env cheap d k,
  ContinuationSound mode env cheap d k ->forall e v,
  (s<-step mode(pureKnot mode fuel)env cheap d e;;run k s)=ret v ->
  exists f,atCore mode f env cheap d e=ret v.
Proof.
  intros mode fuel env cheap d k hk e v hr;destruct e.
  - discriminate.
  - inversion hr;subst;exists 1;reflexivity.
  - inversion hr;subst;exists 1;reflexivity.
  - inversion hr;subst;exists 1;reflexivity.
  - apply bind_ok in hr as[s[hs hr]];cbn[step]in hs.
    apply bind_ok in hs as[head[hh hstep]].
    assert(hspine:whnfApp mode(pureKnot mode fuel)env d k head(getAppArgs(EApp e1 e2))=ret v).
    { rewrite <-step_run;rewrite hstep;exact hr. }
    pose proof(spine_with_continuation(getAppArgs(EApp e1 e2))mode env cheap d fuel k hk
      (getAppFn(EApp e1 e2))head v fuel hh hspine)as h.
    rewrite mkAppN_getApp in h;exact h.
  - inversion hr;subst;exists 1;reflexivity.
  - inversion hr;subst;exists 1;reflexivity.
  - cbn[step bind ret run]in hr;destruct(hk(instantiate1 e3 e2 0)v hr)as[f hf].
    exists(S f);exact hf.
  - inversion hr;subst;exists 1;reflexivity.
  - apply bind_ok in hr as[s[hs hr]];cbn[step]in hs.
    apply bind_ok in hs as[c[hc hs]];apply bind_ok in hs as[red[hp hs]].
    inversion hs;subst s;eapply projection_reproduced;[exact hk|exact hc|exact hp|exact hr].
Qed.
Theorem loop_reproduced:forall budget mode fuel env cheap d e v,
  loop mode(pureKnot mode fuel)env cheap d budget e=ret v ->
  exists f,atCore mode f env cheap d e=ret v.
Proof.
  induction budget;intros;[discriminate|].
  eapply step_reproduced;[|exact H].
  intros term result hr;exact(IHbudget mode fuel env cheap d term result hr).
Qed.
End SpinalCoreLoop.
Print Assumptions SpinalCoreLoop.loop_reproduced.
