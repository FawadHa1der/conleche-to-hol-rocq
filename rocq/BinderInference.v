(** Pure mirrors of the actual full-grade cached binder loops. Exhausting
    the peel budget delegates the residual to the recursive knot. Successful
    optimized lambda inference is reproduced by the original chained body. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold
  CoreReduction CoreInference CoreKnot ResultRefinement CoreFuelMonotonicity
  CachedPrimitiveSyntax BinderAbstraction.
Import ListNotations.
Unset Implicit Arguments.
Module BinderInference.
Import BlockInstallation ListInstantiation CoreReduction CoreKnot ResultRefinement.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Definition lamsLeaf r env d t k fvs stk:Result Expr:=
  bt<-infer r env(d+k)(instantiateList t fvs 0);;
  ret(BinderAbstraction.rebuild d stk(k-1)(CachedPrimitiveSyntax.abstractRange d k bt 0)).
Fixpoint lams r env d fuel t k fvs stk:Result Expr:=match fuel with
  |0=>lamsLeaf r env d t k fvs stk
  |S fuel=>match t with
    |ELam ty body=>let tyo:=instantiateList ty fvs 0 in
      tty<-infer r env(d+k)tyo;;w<-whnf r env(d+k)tty;;match w with
      |ESort _=>lams r env d fuel body(S k)(EFVar(d+k)tyo::fvs)(tyo::stk)
      |_=>fail Invalid FormerSort end
    |_=>lamsLeaf r env d t k fvs stk end end.
Fixpoint pisOut stk v:=match stk with[]=>v|u::rest=>pisOut rest(LIMax u v)end.
Definition pisLeaf r env d t k fvs stk:Result Expr:=
  bt<-infer r env(d+k)(instantiateList t fvs 0);;
  v<-ensureSort r env(d+k)bt;;ret(ESort(pisOut stk v)).
Fixpoint pis r env d fuel t k fvs stk:Result Expr:=match fuel with
  |0=>pisLeaf r env d t k fvs stk
  |S fuel=>match t with
    |EForall ty body=>let tyo:=instantiateList ty fvs 0 in
      tty<-infer r env(d+k)tyo;;u<-ensureSort r env(d+k)tty;;
      pis r env d fuel body(S k)(EFVar(d+k)tyo::fvs)(u::stk)
    |_=>pisLeaf r env d t k fvs stk end end.
Theorem lambda_run:forall mode env d ty body tty u bt fd fb,
  infer(pureKnot mode fd)env d ty=ret tty ->
  whnf(pureKnot mode fd)env d tty=ret(ESort u) ->
  infer(pureKnot mode fb)env(S d)(instantiate1 body(EFVar d ty)0)=ret bt ->
  infer(pureKnot mode(S(Nat.max fd fb)))env d(ELam ty body)=ret(EForall ty(abstract1 bt d 0)).
Proof.
  intros mode env d ty body tty u bt fd fb hi hw hb.
  change(CoreInference.body true(pureKnot mode(Nat.max fd fb))env d(ELam ty body)=ret(EForall ty(abstract1 bt d 0))).
  cbn[CoreInference.body].
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fd(Nat.max fd fb)(Nat.le_max_l fd fb)mode)env d ty tty hi).
  cbn[bind ret];unfold ensureSort.
  rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fd(Nat.max fd fb)(Nat.le_max_l fd fb)mode)env d tty(ESort u)hw).
  cbn[bind ret].
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fd fb)(Nat.le_max_r fd fb)mode)env(S d)(instantiate1 body(EFVar d ty)0)bt hb).
  reflexivity.
Qed.
Theorem lams_leaf_reproduced:forall mode env d t k fvs stk fuel out,length stk=k ->
  lamsLeaf(pureKnot mode fuel)env d t k fvs stk=ret out ->
  exists bt,infer(pureKnot mode fuel)env(d+k)(instantiateList t fvs 0)=ret bt /\
    BinderAbstraction.wrap d stk(k-1)bt=out.
Proof.
  intros mode env d t k fvs stk fuel out hlen hr;unfold lamsLeaf in hr.
  apply bind_ok in hr as[bt[hb hr]];inversion hr;subst out.
  exists bt;split;[exact hb|subst k;symmetry;apply BinderAbstraction.rebuild_length].
Qed.
Theorem lams_reproduced:forall peel mode env d t k fvs stk fuel out,length stk=k ->
  lams(pureKnot mode fuel)env d peel t k fvs stk=ret out ->
  exists fuel' bt,infer(pureKnot mode fuel')env(d+k)(instantiateList t fvs 0)=ret bt /\
    BinderAbstraction.wrap d stk(k-1)bt=out.
Proof.
  induction peel as[|peel ih];intros mode env d t k fvs stk fuel out hlen hr.
  - destruct(lams_leaf_reproduced mode env d t k fvs stk fuel out hlen hr)as[bt[hbt hout]].
    exists fuel,bt;auto.
  - destruct t;try(destruct(lams_leaf_reproduced mode env d _ k fvs stk fuel out hlen hr)as[bt[hbt hout]];exists fuel,bt;auto;fail).
    cbn[lams]in hr;apply bind_ok in hr as[tty[hi hr]].
    apply bind_ok in hr as[w[hw hr]];destruct w;try discriminate.
    destruct(ih mode env d t2(S k)(EFVar(d+k)(instantiateList t1 fvs 0)::fvs)
      (instantiateList t1 fvs 0::stk)fuel out ltac:(cbn[length];lia)hr)as[f'[bt[hb hout]]].
    exists(S(Nat.max fuel f')),(EForall(instantiateList t1 fvs 0)(abstract1 bt(d+k)0));split.
    + rewrite instantiateList_lam;apply(lambda_run mode env(d+k)_ _ tty l bt fuel f');[exact hi|exact hw|].
      rewrite <-BulkFold.cons;replace(S(d+k))with(d+S k)by lia;exact hb.
    + cbn[BinderAbstraction.wrap]in hout.
      replace(S k-1)with k in hout by lia;exact hout.
Qed.
Section Refine.
Variables p q:Calls.
Hypothesis calls:CallsRefine p q.
Theorem lams_leaf_refines:forall env d t k fvs stk,
  Refines(lamsLeaf p env d t k fvs stk)(lamsLeaf q env d t k fvs stk).
Proof. intros;unfold lamsLeaf;steps. Qed.
Theorem lams_refines:forall fuel env d t k fvs stk,
  Refines(lams p env d fuel t k fvs stk)(lams q env d fuel t k fvs stk).
Proof.
  induction fuel;intros;cbn[lams];[apply lams_leaf_refines|].
  destruct t;try apply lams_leaf_refines;steps.
Qed.
Theorem pis_leaf_refines:forall env d t k fvs stk,
  Refines(pisLeaf p env d t k fvs stk)(pisLeaf q env d t k fvs stk).
Proof. intros;unfold pisLeaf;steps;apply ensureSort_refines;exact calls. Qed.
Theorem pis_refines:forall fuel env d t k fvs stk,
  Refines(pis p env d fuel t k fvs stk)(pis q env d fuel t k fvs stk).
Proof.
  induction fuel;intros;cbn[pis];[apply pis_leaf_refines|].
  destruct t;try apply pis_leaf_refines;steps.
Qed.
End Refine.
End BinderInference.
Print Assumptions BinderInference.lams_reproduced.
