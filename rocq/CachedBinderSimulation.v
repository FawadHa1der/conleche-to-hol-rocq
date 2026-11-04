(** Scoped simulation of the cached telescope loops. Every recursive input
    frame follows from the opened binder; array reversal and common fuel
    witnesses are proved, rather than supplied as loop contracts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold
  CoreReduction CoreKnot ResultRefinement CoreFuelMonotonicity SourceFrame SourceReduction
  BinderInference CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedReverseBulk CachedBinderInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBinderSimulation.
Import BlockInstallation ListInstantiation SourceFrame CachedState CachedInvariant ResultRefinement.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem sort:forall s d e u out,CSOK mode env s ->Frame d e ->
  CachedBinderInference.ensureSortI r d e s=ret(u,out) ->CSOK mode env out /\
    exists fuel,CoreReduction.whnf(CoreKnot.pureKnot mode fuel)env d e=ret(ESort u).
Proof.
  intros s d e u out hs he hr;unfold CachedBinderInference.ensureSortI,bindC in hr.
  apply bind_ok in hr as[[w post][hw hr]];cbn[fst snd]in hr;destruct w;try discriminate.
  inversion hr;subst;destruct(CachedFramedCalls.normal mode env r calls s d e hs he(ESort u)out hw)as[ho[hu hf]].
  auto.
Qed.
Theorem lams_leaf:forall s d t k fvs stk v out,CSOK mode env s ->Frame(d+k)(instantiateList t(rev fvs)0) ->
  CachedBinderInference.lamsLeafI r d t k fvs stk s=ret(v,out) ->CSOK mode env out /\
    exists fuel,BinderInference.lamsLeaf(CoreKnot.pureKnot mode fuel)env d t k(rev fvs)stk=ret v.
Proof.
  intros s d t k fvs stk v out hs ht hr;rewrite CachedBinderInference.lams_leaf in hr;unfold bindC in hr.
  apply bind_ok in hr as[[bt post][hi hr]];cbn[fst snd]in hr;inversion hr;subst.
  destruct(CachedFramedCalls.inference mode env r calls s(d+k)(instantiateList t(rev fvs)0)hs ht bt out hi)as[ho[hb[f hf]]].
  split;[exact ho|exists f];unfold BinderInference.lamsLeaf;cbn[unaryCall]in hf;rewrite hf;reflexivity.
Qed.
Theorem pis_leaf:forall s d t k fvs stk v out,CSOK mode env s ->Frame(d+k)(instantiateList t(rev fvs)0) ->
  CachedBinderInference.pisLeafI r d t k fvs stk s=ret(v,out) ->CSOK mode env out /\
    exists fuel,BinderInference.pisLeaf(CoreKnot.pureKnot mode fuel)env d t k(rev fvs)stk=ret v.
Proof.
  intros s d t k fvs stk v out hs ht hr;rewrite CachedBinderInference.pis_leaf in hr;unfold bindC in hr.
  apply bind_ok in hr as[[bt post][hi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr;inversion hr;subst.
  destruct(CachedFramedCalls.inference mode env r calls s(d+k)(instantiateList t(rev fvs)0)hs ht bt post hi)as[hp[hb[fi hfi]]].
  destruct(sort post(d+k)bt u out hp hb hu)as[ho[fu hfu]].
  split;[exact ho|exists(Nat.max fi fu)];unfold BinderInference.pisLeaf.
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fu)(Nat.le_max_l fi fu)mode)env(d+k)(instantiateList t(rev fvs)0)bt hfi);cbn[bind ret].
  unfold CoreReduction.ensureSort.
  rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max fi fu)(Nat.le_max_r fi fu)mode)env(d+k)bt(ESort u)hfu);reflexivity.
Qed.
Lemma open_scope:forall d k ty body fvs,
  Frame(d+k)(instantiateList ty(rev fvs)0) ->
  WScoped(d+k)(instantiateList body(rev fvs)1) ->
  BlockPositivity.BlockPositivity.bvarBound(instantiateList body(rev fvs)1)<=1 ->
  LeavesBounded(instantiateList body(rev fvs)1) ->
  Frame(d+S k)(instantiateList body(rev(fvs++[EFVar(d+k)(instantiateList ty(rev fvs)0)]))0).
Proof.
  intros;rewrite rev_app_distr;cbn[rev app];rewrite BulkFold.cons.
  replace(d+S k)with(S(d+k))by lia;apply frame_open;assumption.
Qed.
Theorem lams:forall peel s d t k fvs stk v out,
  CSOK mode env s ->Frame(d+k)(instantiateList t(rev fvs)0) ->
  CachedBinderInference.lamsI r d peel t k fvs stk s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    BinderInference.lams(CoreKnot.pureKnot mode fuel)env d peel t k(rev fvs)stk=ret v.
Proof.
  induction peel as[|peel ih];intros s d t k fvs stk v out hs ht hr.
  - exact(lams_leaf s d t k fvs stk v out hs ht hr).
  - destruct t;try(exact(lams_leaf s d _ k fvs stk v out hs ht hr)).
    cbn[CachedBinderInference.lamsI]in hr;unfold bindC at 1 in hr.
    rewrite CachedReverseBulk.reverse_effect in hr;cbn[bind ret fst snd]in hr;unfold bindC in hr.
    apply bind_ok in hr as[[tty post][hi hr]];cbn[fst snd]in hr.
    apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr.
    rewrite instantiateList_lam in ht;apply SourceReduction.frame_lam in ht as[hd[hw[hb hl]]].
    destruct(CachedFramedCalls.inference mode env r calls s(d+k)(instantiateList t1(rev fvs)0)hs hd tty post hi)as[hp[htty[fi hfi]]].
    destruct(sort post(d+k)tty u post' hp htty hu)as[hp'[fu hfu]].
    destruct(ih post' d t2(S k)(fvs++[EFVar(d+k)(instantiateList t1(rev fvs)0)])
      (instantiateList t1(rev fvs)0::stk)v out hp'(open_scope d k t1 t2 fvs hd hw hb hl)hr)as[ho[fr hfr]].
    split;[exact ho|exists(Nat.max fi(Nat.max fu fr))];cbn[BinderInference.lams].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi(Nat.max fu fr))(Nat.le_max_l _ _)mode)env(d+k)(instantiateList t1(rev fvs)0)tty hfi);cbn[bind ret].
    rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max fi(Nat.max fu fr))ltac:(lia)mode)env(d+k)tty(ESort u)hfu);cbn[bind ret].
    rewrite rev_app_distr in hfr;cbn[rev app]in hfr.
    exact(BinderInference.lams_refines _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fi(Nat.max fu fr))ltac:(lia)mode)
      peel env d t2(S k)(EFVar(d+k)(instantiateList t1(rev fvs)0)::rev fvs)(instantiateList t1(rev fvs)0::stk)v hfr).
Qed.
Theorem pis:forall peel s d t k fvs stk v out,
  CSOK mode env s ->Frame(d+k)(instantiateList t(rev fvs)0) ->
  CachedBinderInference.pisI r d peel t k fvs stk s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    BinderInference.pis(CoreKnot.pureKnot mode fuel)env d peel t k(rev fvs)stk=ret v.
Proof.
  induction peel as[|peel ih];intros s d t k fvs stk v out hs ht hr.
  - exact(pis_leaf s d t k fvs stk v out hs ht hr).
  - destruct t;try(exact(pis_leaf s d _ k fvs stk v out hs ht hr)).
    cbn[CachedBinderInference.pisI]in hr;unfold bindC at 1 in hr.
    rewrite CachedReverseBulk.reverse_effect in hr;cbn[bind ret fst snd]in hr;unfold bindC in hr.
    apply bind_ok in hr as[[tty post][hi hr]];cbn[fst snd]in hr.
    apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr.
    rewrite BulkFold.forall_node in ht;apply SourceReduction.frame_pi in ht as[hd[hw[hb hl]]].
    destruct(CachedFramedCalls.inference mode env r calls s(d+k)(instantiateList t1(rev fvs)0)hs hd tty post hi)as[hp[htty[fi hfi]]].
    destruct(sort post(d+k)tty u post' hp htty hu)as[hp'[fu hfu]].
    destruct(ih post' d t2(S k)(fvs++[EFVar(d+k)(instantiateList t1(rev fvs)0)])
      (u::stk)v out hp'(open_scope d k t1 t2 fvs hd hw hb hl)hr)as[ho[fr hfr]].
    split;[exact ho|exists(Nat.max fi(Nat.max fu fr))];cbn[BinderInference.pis].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi(Nat.max fu fr))(Nat.le_max_l _ _)mode)env(d+k)(instantiateList t1(rev fvs)0)tty hfi);cbn[bind ret].
    unfold CoreReduction.ensureSort.
    rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max fi(Nat.max fu fr))ltac:(lia)mode)env(d+k)tty(ESort u)hfu);cbn[bind ret].
    rewrite rev_app_distr in hfr;cbn[rev app]in hfr.
    exact(BinderInference.pis_refines _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fi(Nat.max fu fr))ltac:(lia)mode)
      peel env d t2(S k)(EFVar(d+k)(instantiateList t1(rev fvs)0)::rev fvs)(u::stk)v hfr).
Qed.
End Simulation.
End CachedBinderSimulation.
Print Assumptions CachedBinderSimulation.lams.
Print Assumptions CachedBinderSimulation.pis.
