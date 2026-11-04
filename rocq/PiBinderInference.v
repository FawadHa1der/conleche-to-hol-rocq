(** The cached Pi telescope's sort fold is reproduced by the actual
    one-binder-at-a-time inference rule. Each omitted intermediate sort
    check is proved to succeed on the constructed sort at adequate fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold
  CoreReduction CoreInference CoreKnot CoreRigid ResultRefinement CoreFuelMonotonicity
  SpinalInference BinderInference.
Import ListNotations.
Unset Implicit Arguments.
Module PiBinderInference.
Import BlockInstallation ListInstantiation CoreReduction CoreKnot ResultRefinement BinderInference.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Fixpoint wrap r env d stk j bt:Result Expr:=match stk with
  |[]=>ret bt|u::rest=>v<-ensureSort r env(d+j+1)bt;;wrap r env d rest(j-1)(ESort(LIMax u v))end.
Theorem wrap_refines:forall p q,CallsRefine p q ->forall stk env d j bt,
  Refines(wrap p env d stk j bt)(wrap q env d stk j bt).
Proof.
  intros p q h stk;induction stk;intros;cbn[wrap];[apply reflexive|].
  apply bind_refines;[apply ensureSort_refines;exact h|intros;apply IHstk].
Qed.
Lemma sort_normal:forall mode fuel env d u,2<=fuel ->
  whnf(pureKnot mode fuel)env d(ESort u)=ret(ESort u).
Proof.
  intros mode[|[|fuel]]env d u h;try lia.
  change(whnfBody(pureKnot mode(S fuel))env d(ESort u)=ret(ESort u)).
  unfold whnfBody;destruct SpinalInference.loop_positive as[n hn];rewrite hn;cbn[whnfLoop];unfold whnfStep.
  rewrite CoreRigid.core_rigid by reflexivity;cbn[bind ret].
  rewrite CoreRigid.native_none by reflexivity;reflexivity.
Qed.
Theorem wrap_sort:forall stk mode fuel env d j v,2<=fuel ->
  wrap(pureKnot mode fuel)env d stk j(ESort v)=ret(ESort(pisOut stk v)).
Proof.
  induction stk as[|u stk ih];intros;[reflexivity|].
  cbn[wrap pisOut];unfold ensureSort;rewrite sort_normal by assumption.
  cbn[bind ret];apply ih;assumption.
Qed.
Theorem forall_run:forall mode env d ty body tty u bt v fd fb,
  infer(pureKnot mode fd)env d ty=ret tty ->
  ensureSort(pureKnot mode fd)env d tty=ret u ->
  infer(pureKnot mode fb)env(S d)(instantiate1 body(EFVar d ty)0)=ret bt ->
  ensureSort(pureKnot mode fb)env(S d)bt=ret v ->
  infer(pureKnot mode(S(Nat.max fd fb)))env d(EForall ty body)=ret(ESort(LIMax u v)).
Proof.
  intros mode env d ty body tty u bt v fd fb hi hu hb hv.
  change(CoreInference.body true(pureKnot mode(Nat.max fd fb))env d(EForall ty body)=ret(ESort(LIMax u v))).
  cbn[CoreInference.body].
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fd(Nat.max fd fb)(Nat.le_max_l fd fb)mode)env d ty tty hi);cbn[bind ret].
  rewrite(ensureSort_refines _ _(CoreFuelMonotonicity.all_slots fd(Nat.max fd fb)(Nat.le_max_l fd fb)mode)env d tty u hu);cbn[bind ret].
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fd fb)(Nat.le_max_r fd fb)mode)env(S d)(instantiate1 body(EFVar d ty)0)bt hb);cbn[bind ret].
  rewrite(ensureSort_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fd fb)(Nat.le_max_r fd fb)mode)env(S d)bt v hv);reflexivity.
Qed.
Theorem leaf_reproduced:forall mode env d t k fvs stk fuel out,length stk=k ->1<=k ->
  pisLeaf(pureKnot mode fuel)env d t k fvs stk=ret out ->
  exists fuel' bt,infer(pureKnot mode fuel')env(d+k)(instantiateList t fvs 0)=ret bt /\
    wrap(pureKnot mode fuel')env d stk(k-1)bt=ret out.
Proof.
  intros mode env d t k fvs stk fuel out hlen hk hr;unfold pisLeaf in hr.
  apply bind_ok in hr as[bt[hb hr]];apply bind_ok in hr as[v[hv hr]];inversion hr;subst out.
  exists(Nat.max fuel 2),bt;split.
  - exact(full_refines _ _(CoreFuelMonotonicity.all_slots fuel(Nat.max fuel 2)(Nat.le_max_l fuel 2)mode)env(d+k)(instantiateList t fvs 0)bt hb).
  - destruct stk as[|u stk];[cbn[length]in hlen;lia|].
    cbn[wrap pisOut];replace(d+(k-1)+1)with(d+k)by lia.
    rewrite(ensureSort_refines _ _(CoreFuelMonotonicity.all_slots fuel(Nat.max fuel 2)(Nat.le_max_l fuel 2)mode)env(d+k)bt v hv).
    cbn[bind ret];apply wrap_sort;apply Nat.le_max_r.
Qed.
Theorem reproduced:forall peel mode env d t k fvs stk fuel out,length stk=k ->1<=k ->
  pis(pureKnot mode fuel)env d peel t k fvs stk=ret out ->
  exists fuel' bt,infer(pureKnot mode fuel')env(d+k)(instantiateList t fvs 0)=ret bt /\
    wrap(pureKnot mode fuel')env d stk(k-1)bt=ret out.
Proof.
  induction peel as[|peel ih];intros mode env d t k fvs stk fuel out hlen hk hr.
  - exact(leaf_reproduced mode env d t k fvs stk fuel out hlen hk hr).
  - destruct t;try(exact(leaf_reproduced mode env d _ k fvs stk fuel out hlen hk hr)).
    cbn[pis]in hr;apply bind_ok in hr as[tty[hi hr]];apply bind_ok in hr as[u[hu hr]].
    destruct(ih mode env d t2(S k)(EFVar(d+k)(instantiateList t1 fvs 0)::fvs)(u::stk)fuel out
      ltac:(cbn[length];lia)ltac:(lia)hr)as[f'[bt[hb hwrap]]].
    cbn[wrap]in hwrap;replace(S k-1)with k in hwrap by lia.
    apply bind_ok in hwrap as[v[hv hout]].
    exists(S(Nat.max fuel f')),(ESort(LIMax u v));split.
    + rewrite BulkFold.forall_node;apply(forall_run mode env(d+k)_ _ tty u bt v fuel f');[exact hi|exact hu| |].
      * rewrite <-BulkFold.cons;replace(S(d+k))with(d+S k)by lia;exact hb.
      * replace(S(d+k))with(d+k+1)by lia;exact hv.
    + exact(wrap_refines _ _(CoreFuelMonotonicity.all_slots f'(S(Nat.max fuel f'))ltac:(lia)mode)stk env d(k-1)(ESort(LIMax u v))out hout).
Qed.
End PiBinderInference.
Print Assumptions PiBinderInference.reproduced.
