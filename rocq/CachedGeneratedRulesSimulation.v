(** Actual generated rule checking at the bare-recursion overlay. Each
    inference flushes before and after the overlay query, and the source
    closed-rule guards supply every query frame. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame SourceConstants SourceIndex
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedGuards CachedGuardLists
  CachedBlockRecCheck CachedRuleQueries BlockGeneratedRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGeneratedRulesSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(envT envR:Env)(feT feR:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookupT:forall n,SourceIndex.find feT n=Env_find envT n.
Hypothesis lookupR:forall n,SourceIndex.find feR n=Env_find envR n.
Hypothesis calls:CachedFramedCalls.Related mode envR r.
Ltac pure_unit h run:=let post:=fresh "post" in let he:=fresh "he" in
  apply bind_run in run as[[][post[h run]]];apply lift_run in h as[h he];subst post.
Theorem rule:forall s cv n gen value out,CSOK mode envT s->
  K.classRuleOk(CachedRuleQueries.operations r)feT feR cv n gen s=ret(value,out)->
  CSOK mode envT out/\Frame 0 value/\exists fuel,classRuleOk(ops mode fuel)envT envR cv n gen=ret value.
Proof.
  intros s cv n gen value out hs hr;unfold K.classRuleOk in hr.
  rewrite(CachedGuards.resolution_corresponds feR envR lookupR)in hr.
  pure_unit hclosed hr;pure_unit hlps hr;pure_unit hresolve hr.
  assert(hframe:Frame 0 gen).
  { apply guard_ok in hclosed as[hc _];apply andb_true_iff in hc as[hb hf];apply negb_true_iff in hf;apply bounded_spec in hb.
    apply SourceConstants.closed_frame;[exact hf|lia]. }
  apply bind_run in hr as[ty[post[hi hr]]].
  apply bind_run in hr as[q[final[hq hr]]];apply lift_run in hq as[hq he];subst final.
  rewrite(CachedGuardLists.expressions feT envT lookupT)in hr;pure_unit hdomains hr;inversion hr;subst value out.
  destruct(CachedRuleQueries.run mode envT envR r calls s 0 gen ty post hs hframe hi)as[ho[f hf]].
  split;[exact ho|split;[exact hframe|exists f]].
  unfold classRuleOk;rewrite hclosed;cbn[bind ret];rewrite hlps;cbn[bind ret];rewrite hresolve;cbn[bind ret].
  unfold ops;cbn[CoreReduction.checkerOps opInfer];rewrite hf;cbn[bind ret];rewrite hq;cbn[bind ret];rewrite hdomains;reflexivity.
Qed.
Theorem rules:forall xs s g recOf cv c value out,CSOK mode envT s->
  K.classRulesOk(CachedRuleQueries.operations r)feT feR g recOf cv c xs s=ret(value,out)->
  CSOK mode envT out/\Forall(Frame 0)value/\exists fuel,classRulesOk(ops mode fuel)envT envR g recOf cv c xs=ret value.
Proof.
  intro xs;induction xs as[|x xs ih];intros s g recOf cv c value out hs hr;cbn[K.classRulesOk]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - apply bind_run in hr as[gen[post[hgen hr]]];apply lift_run in hgen as[hgen he];subst post.
    apply bind_run in hr as[rhs[post[hbody hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst value out.
    destruct(rule s cv(genNumParams g+length(genSlots g)+ctorNumFields x)gen rhs post hs hbody)as[hp[hframe[f hf]]].
    destruct(ih post g recOf cv c rest final hp ht)as[ho[hframes[ft hft]]].
    split;[exact ho|split;[constructor;assumption|exists(Nat.max f ft)]];cbn[classRulesOk];rewrite hgen;cbn[bind ret].
    rewrite(BlockGeneratedRefinement.rule(ops mode f)(ops mode(Nat.max f ft))(ops_mono mode f(Nat.max f ft)ltac:(lia))envT envR cv _ gen rhs hf);cbn[bind ret].
    rewrite(BlockGeneratedRefinement.rules(ops mode ft)(ops mode(Nat.max f ft))(ops_mono mode ft(Nat.max f ft)ltac:(lia))xs envT envR g recOf cv c rest hft);reflexivity.
Qed.
Theorem recursors:forall cvs cs s g recOf value out,CSOK mode envT s->
  K.classRecsRulesOk(CachedRuleQueries.operations r)feT feR g recOf cvs cs s=ret(value,out)->
  CSOK mode envT out/\Forall(fun q=>Forall(Frame 0)(snd(snd q)))value/\
  exists fuel,classRecsRulesOk(ops mode fuel)envT envR g recOf cvs cs=ret value.
Proof.
  intro cvs;induction cvs as[|cv cvs ih];intros[|c cs]s g recOf value out hs hr;cbn[K.classRecsRulesOk]in hr;
    try(inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]]).
  apply bind_run in hr as[rhss[post[hbody hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst value out.
  destruct(rules(nth c(genCtors g)[])s g recOf cv c rhss post hs hbody)as[hp[hframe[f hf]]].
  destruct(ih cs post g recOf rest final hp ht)as[ho[hframes[ft hft]]].
  split;[exact ho|split;[constructor;assumption|exists(Nat.max f ft)]];cbn[classRecsRulesOk].
  rewrite(BlockGeneratedRefinement.rules(ops mode f)(ops mode(Nat.max f ft))(ops_mono mode f(Nat.max f ft)ltac:(lia))(nth c(genCtors g)[])envT envR g recOf cv c rhss hf);cbn[bind ret].
  rewrite(BlockGeneratedRefinement.rec_rules(ops mode ft)(ops mode(Nat.max f ft))(ops_mono mode ft(Nat.max f ft)ltac:(lia))cvs cs envT envR g recOf rest hft);reflexivity.
Qed.
End Simulation.
End CachedGeneratedRulesSimulation.
Print Assumptions CachedGeneratedRulesSimulation.recursors.
