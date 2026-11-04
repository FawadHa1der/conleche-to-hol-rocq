(** Pure value/continuation mirrors of the actual cached bulk-beta walk.
    One peeled group makes exactly one continuation call. The application
    step retains source iota order and is the original core body's tail. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold MajorPreparation
  CoreReduction CoreKnot ResultRefinement MajorRefinement CoreFuelMonotonicity.
Import ListNotations.
Unset Implicit Arguments.
Module SpinalReduction.
Import BlockInstallation ListInstantiation CoreReduction CoreKnot ResultRefinement.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Inductive Step:=Done(whnf:Expr)|Continue(next:Expr).
Definition run(k:Expr->Result Expr)step:=match step with Done v=>ret v|Continue e=>k e end.
Fixpoint peelTerm t acc args{struct args}:=match args with
  |[]=>instantiateList t acc 0
  |a::rest=>match t with
    |ELam _ body=>peelTerm body(a::acc)rest
    |_=>mkAppN(instantiateList t acc 0)(a::rest)end end.
Definition betaPeel(k:Expr->Result Expr)t acc args:=k(peelTerm t acc args).
Definition appStep mode r env d(k:Expr->Result Expr)w a:=match w with
  |ELam _ body=>k(instantiate1 body a 0)
  |_=>step<-MajorPreparation.runIota mode(majorCalls r)env d(EApp w a);;
    match step with Some e=>k e|None=>ret(EApp w a)end end.
Fixpoint whnfApp mode r env d(k:Expr->Result Expr)v args:=match args with
  |[]=>ret v|a::rest=>match v with
    |ELam _ body=>betaPeel k body[a]rest
    |_=>step<-MajorPreparation.runIota mode(majorCalls r)env d(EApp v a);;
      match step with Some e=>k(mkAppN e rest)|None=>whnfApp mode r env d k(EApp v a)rest end end end.
Fixpoint whnfAppStep mode r env d v args:Result Step:=match args with
  |[]=>ret(Done v)|a::rest=>match v with
    |ELam _ body=>ret(Continue(peelTerm body[a]rest))
    |_=>step<-MajorPreparation.runIota mode(majorCalls r)env d(EApp v a);;
      match step with Some e=>ret(Continue(mkAppN e rest))|None=>whnfAppStep mode r env d(EApp v a)rest end end end.
Theorem step_run:forall args mode r env d k v,
  (s<-whnfAppStep mode r env d v args;;run k s)=whnfApp mode r env d k v args.
Proof.
  induction args;intros;[reflexivity|destruct v;cbn[whnfAppStep whnfApp betaPeel];try reflexivity].
  all:match goal with|-context[MajorPreparation.runIota ?m ?r ?en ?dep ?e]=>destruct(MajorPreparation.runIota m r en dep e)as[error|[next|]]end;
    cbn[bind ret run];try reflexivity;apply IHargs.
Qed.
Theorem body_app:forall mode r env cheap d f a,
  whnfCoreBody mode r env cheap d(EApp f a)=
  (w<-whnfCore r cheap env d f;;appStep mode r env d(whnfCore r cheap env d)w a).
Proof. reflexivity. Qed.
Section Refine.
Variables p q:Calls.
Hypothesis calls:CallsRefine p q.
Variables k l:Expr->Result Expr.
Hypothesis continuation:forall e,Refines(k e)(l e).
Theorem app_refines:forall mode env d w a,
  Refines(appStep mode p env d k w a)(appStep mode q env d l w a).
Proof.
  intros;unfold appStep;destruct w;try apply continuation.
  all:apply bind_refines.
  all:try(solve[apply MajorRefinement.iota;apply MajorRefinement.major_calls;exact calls]).
  all:intros[step|];[apply continuation|apply reflexive].
Qed.
Theorem spine_refines:forall args mode env d v,
  Refines(whnfApp mode p env d k v args)(whnfApp mode q env d l v args).
Proof.
  induction args;intros;[apply reflexive|].
  destruct v;cbn[whnfApp betaPeel];try apply continuation.
  all:apply bind_refines.
  all:try(solve[apply MajorRefinement.iota;apply MajorRefinement.major_calls;exact calls]).
  all:intros[step|];[apply continuation|apply IHargs].
Qed.
End Refine.
Definition atCore mode fuel env cheap d:=whnfCore(pureKnot mode fuel)cheap env d.
Lemma core_mono:forall mode f g env cheap d e v,f<=g ->atCore mode f env cheap d e=ret v ->atCore mode g env cheap d e=ret v.
Proof. intros;exact(core_refines _ _(CoreFuelMonotonicity.all_slots f g H mode)cheap env d e v H0). Qed.
Theorem app_mono:forall mode f g env cheap d w a v,f<=g ->
  appStep mode(pureKnot mode f)env d(atCore mode f env cheap d)w a=ret v ->
  appStep mode(pureKnot mode g)env d(atCore mode g env cheap d)w a=ret v.
Proof.
  intros mode f g env cheap d w a v h;apply app_refines;[apply CoreFuelMonotonicity.all_slots;exact h|].
  intros e x hr;exact(core_mono mode f g env cheap d e x h hr).
Qed.
Theorem spine_mono:forall mode f g env cheap d args w v,f<=g ->
  whnfApp mode(pureKnot mode f)env d(atCore mode f env cheap d)w args=ret v ->
  whnfApp mode(pureKnot mode g)env d(atCore mode g env cheap d)w args=ret v.
Proof.
  intros mode f g env cheap d args w v h;apply spine_refines;[apply CoreFuelMonotonicity.all_slots;exact h|].
  intros e x hr;exact(core_mono mode f g env cheap d e x h hr).
Qed.
Theorem split_application:forall mode fuel env cheap d f a v,
  atCore mode fuel env cheap d(EApp f a)=ret v ->
  exists lower w,fuel=S lower /\atCore mode lower env cheap d f=ret w /\
    appStep mode(pureKnot mode lower)env d(atCore mode lower env cheap d)w a=ret v.
Proof.
  intros mode[|fuel]env cheap d f a v hr;[discriminate|].
  change(whnfCoreBody mode(pureKnot mode fuel)env cheap d(EApp f a)=ret v)in hr.
  rewrite body_app in hr;apply bind_ok in hr as[w[hw hr]];exists fuel,w;auto.
Qed.
End SpinalReduction.
Print Assumptions SpinalReduction.step_run.
Print Assumptions SpinalReduction.split_application.
