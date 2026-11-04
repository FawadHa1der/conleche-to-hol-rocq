(** Last-argument decomposition of the optimized beta/iota spine. A single
    common fuel is reconstructed even when an iota result or a peeled group
    delegates an entire residual application to the continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold MajorPreparation
  CoreReduction CoreKnot CoreRigid ResultRefinement MajorRefinement CoreFuelMonotonicity SpinalReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SpinalReductionSplit.
Import BlockInstallation ListInstantiation CoreReduction CoreKnot ResultRefinement SpinalReduction.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Lemma append_one:forall xs f a,mkAppN f(xs++[a])=EApp(mkAppN f xs)a.
Proof. intros;rewrite mkAppN_app;reflexivity. Qed.
Lemma peel_nonlam:forall t,(forall A B,t<>ELam A B) ->forall acc args,
  peelTerm t acc args=mkAppN(instantiateList t acc 0)args.
Proof. intros t hn acc[|a args];[reflexivity|destruct t;try reflexivity;exfalso;apply(hn t1 t2);reflexivity]. Qed.
Lemma peel_stopped_split:forall mode fuel env cheap d t acc xs a v,
  (forall A B,t<>ELam A B) ->atCore mode fuel env cheap d(peelTerm t acc(xs++[a]))=ret v ->
  exists lower w,atCore mode lower env cheap d(peelTerm t acc xs)=ret w /\
    appStep mode(pureKnot mode lower)env d(atCore mode lower env cheap d)w a=ret v.
Proof.
  intros mode fuel env cheap d t acc xs a v hn hr;rewrite peel_nonlam,append_one in hr by exact hn.
  destruct(split_application mode fuel env cheap d _ a v hr)as[lower[w[hf[hw hs]]]].
  exists lower,w;rewrite peel_nonlam by exact hn;auto.
Qed.
Theorem peel_split:forall xs mode fuel env cheap d t acc a v,
  atCore mode fuel env cheap d(peelTerm t acc(xs++[a]))=ret v ->
  exists lower w,atCore mode lower env cheap d(peelTerm t acc xs)=ret w /\
    appStep mode(pureKnot mode lower)env d(atCore mode lower env cheap d)w a=ret v.
Proof.
  induction xs as[|x xs ih];intros mode fuel env cheap d t acc a v hr.
  - destruct t;try(eapply peel_stopped_split;[intros;discriminate|exact hr]).
    cbn[app peelTerm]in hr;cbn[peelTerm].
    exists(S fuel),(ELam(instantiateList t1 acc 0)(instantiateList t2 acc 1));split.
    + rewrite instantiateList_lam;apply CoreRigid.core_rigid;reflexivity.
    + cbn[appStep];rewrite <-BulkFold.cons;exact(core_mono mode fuel(S fuel)env cheap d _ v ltac:(lia)hr).
  - destruct t;try(eapply peel_stopped_split;[intros;discriminate|exact hr]).
    exact(ih mode fuel env cheap d t2(x::acc)a v hr).
Qed.
Lemma spine_single:forall mode r env d k v a,whnfApp mode r env d k v[a]=appStep mode r env d k v a.
Proof.
  intros;destruct v;cbn[whnfApp appStep betaPeel peelTerm];try reflexivity.
  unfold betaPeel;cbn[peelTerm];rewrite BulkFold.cons;reflexivity.
Qed.
Lemma spine_nonlam:forall mode r env d k v a args,(forall A B,v<>ELam A B) ->
  whnfApp mode r env d k v(a::args)=
    (step<-MajorPreparation.runIota mode(majorCalls r)env d(EApp v a);;
      match step with Some e=>k(mkAppN e args)|None=>whnfApp mode r env d k(EApp v a)args end).
Proof. intros;destruct v;try reflexivity;exfalso;apply(H v1 v2);reflexivity. Qed.
Lemma iota_mono:forall mode f g env d e v,f<=g ->
  MajorPreparation.runIota mode(majorCalls(pureKnot mode f))env d e=ret v ->
  MajorPreparation.runIota mode(majorCalls(pureKnot mode g))env d e=ret v.
Proof.
  intros mode f g env d e v h;apply MajorRefinement.iota;apply MajorRefinement.major_calls;apply CoreFuelMonotonicity.all_slots;exact h.
Qed.
Theorem spine_split:forall xs mode fuel env cheap d head a v,
  whnfApp mode(pureKnot mode fuel)env d(atCore mode fuel env cheap d)head(xs++[a])=ret v ->
  exists lower w,whnfApp mode(pureKnot mode lower)env d(atCore mode lower env cheap d)head xs=ret w /\
    appStep mode(pureKnot mode lower)env d(atCore mode lower env cheap d)w a=ret v.
Proof.
  induction xs as[|x xs ih];intros mode fuel env cheap d head a v hr.
  - exists fuel,head;split;[reflexivity|rewrite <-spine_single;exact hr].
  - assert(nonlam:forall h,(forall A B,h<>ELam A B) ->
      whnfApp mode(pureKnot mode fuel)env d(atCore mode fuel env cheap d)h((x::xs)++[a])=ret v ->
      exists lower w,whnfApp mode(pureKnot mode lower)env d(atCore mode lower env cheap d)h(x::xs)=ret w /\
      appStep mode(pureKnot mode lower)env d(atCore mode lower env cheap d)w a=ret v).
    { intros h hn hrun;cbn[app]in hrun;rewrite spine_nonlam in hrun by exact hn.
      destruct(MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d(EApp h x))as[err|[next|]]eqn:hi;[discriminate| |].
      - cbn[bind ret]in hrun;rewrite append_one in hrun.
        destruct(split_application mode fuel env cheap d(mkAppN next xs)a v hrun)as[g[w[hfg[hw hstep]]]].
        exists fuel,w;split.
        + rewrite spine_nonlam,hi by exact hn;cbn[bind ret];exact(core_mono mode g fuel env cheap d _ w ltac:(lia)hw).
        + exact(app_mono mode g fuel env cheap d w a v ltac:(lia)hstep).
      - cbn[bind ret]in hrun;destruct(ih mode fuel env cheap d(EApp h x)a v hrun)as[g[w[hw hstep]]].
        exists(Nat.max fuel g),w;split.
        + rewrite spine_nonlam by exact hn.
          rewrite(iota_mono mode fuel(Nat.max fuel g)env d(EApp h x)None(Nat.le_max_l fuel g)hi);cbn[bind ret].
          exact(spine_mono mode g(Nat.max fuel g)env cheap d xs(EApp h x)w(Nat.le_max_r fuel g)hw).
        + exact(app_mono mode g(Nat.max fuel g)env cheap d w a v(Nat.le_max_r fuel g)hstep). }
    destruct head;try(apply nonlam;[intros;discriminate|exact hr]).
    exact(peel_split xs mode fuel env cheap d head2[x]a v hr).
Qed.
End SpinalReductionSplit.
Print Assumptions SpinalReductionSplit.peel_split.
Print Assumptions SpinalReductionSplit.spine_split.
