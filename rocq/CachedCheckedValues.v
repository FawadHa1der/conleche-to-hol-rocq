(** The actual declaration guards supply all frames needed by cached
    type/value checking. Consecutive shared-state checks reproduce both
    source checks at one explicitly constructed finite fuel. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceFrame SourceConstants SourceValues SourceCheckerSplit
  ResultRefinement CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedDeclarationSimulation.
Unset Implicit Arguments.
Module CachedCheckedValues.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Definition check r env cv value:CheckCM unit:=bindC(constantI r env cv)(fun _=>checkedValueI r env cv value).
Lemma header_frame:forall env cv,SourceCheckerSplit.installHeader env cv=ret tt->Frame 0(cv_type cv).
Proof.
  intros env cv h;unfold SourceCheckerSplit.installHeader in h.
  do 3(apply bind_ok in h as[?[_ h]]).
  apply bind_ok in h as[u[hb h]];apply bind_ok in h as[v[hf h]].
  apply guard_ok in hb as[hb _];apply guard_ok in hf as[hf _];apply negb_true_iff in hf;apply bounded_spec in hb.
  apply SourceConstants.closed_frame;[exact hf|lia].
Qed.
Lemma value_frame:forall env cv value,SourceCheckerSplit.installValueGuards env cv value=ret tt->Frame 0 value.
Proof.
  intros env cv value h;unfold SourceCheckerSplit.installValueGuards in h.
  apply bind_ok in h as[u[hb h]];apply bind_ok in h as[v[hf h]].
  apply guard_ok in hb as[hb _];apply guard_ok in hf as[hf _];apply negb_true_iff in hf;apply bounded_spec in hb.
  apply SourceConstants.closed_frame;[exact hf|lia].
Qed.
Lemma deferred_value_guards:forall r env g s out,
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  groupI r env g s=ret(tt,out)->
  SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt.
Proof.
  intros r env g s out old hr;unfold groupI in hr;
    apply bind_run in hr as[u[post[hu hr]]];apply bind_run in hr as[x[post'[hg hr]]].
  apply lift_run in hg as[hg hp];destruct x.
  destruct(SourceCheckerSplit.kind g)eqn:hk;try(apply old;discriminate).
  unfold SourceCheckerSplit.theoremGuards in hg;apply bind_ok in hg as[ok[hu' hg]];
    apply bind_ok in hg as[[][hok hg]];exact hg.
Qed.
Lemma constant_monotone:forall mode f g,f<=g->forall env cv,
  Refines(checkConstantVal(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env cv)
    (checkConstantVal(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env cv).
Proof.
  intros mode f g h env cv;rewrite !SourceCheckerSplit.constant_split;apply bind_refines;[apply reflexive|intro].
  rewrite !typeCheck_reference;apply bind_refines;[apply CachedDeclarationSimulation.type_monotone;exact h|intro;apply reflexive].
Qed.
Lemma value_monotone:forall mode f g,f<=g->forall env cv value,
  Refines(SourceValues.checkValue(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env cv value)
    (SourceValues.checkValue(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env cv value).
Proof.
  intros mode f g h env cv value;rewrite !SourceCheckerSplit.value_split;apply bind_refines;
    [apply reflexive|intro;apply CachedDeclarationSimulation.value_monotone;exact h].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem constant:forall s cv out,CSOK mode env s->constantI r env cv s=ret(tt,out)->
  CSOK mode env out /\Frame 0(cv_type cv) /\exists fuel,checkConstantVal(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv=ret tt.
Proof.
  intros s cv out hs hr;unfold constantI in hr;apply bind_run in hr as[x[post[hh hr]]];apply lift_run in hh as[hh hp];subst post;destruct x.
  apply bind_run in hr as[u[post[hu hr]]];inversion hr;subst post.
  pose proof(header_frame env cv hh)as ht.
  destruct(CachedDeclarationSimulation.type_check mode env r calls s cv u out hs ht hu)as[ho[f hf]].
  split;[exact ho|split;[exact ht|exists f]];rewrite SourceCheckerSplit.constant_split,hh;cbn[bind ret].
  rewrite typeCheck_reference,hf;reflexivity.
Qed.
Theorem value:forall s cv value out,CSOK mode env s->Frame 0(cv_type cv)->checkedValueI r env cv value s=ret(tt,out)->
  CSOK mode env out /\exists fuel,SourceValues.checkValue(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv value=ret tt.
Proof.
  intros s cv value out hs ht hr;unfold checkedValueI in hr;apply bind_run in hr as[x[post[hg hr]]];apply lift_run in hg as[hg hp];subst post;destruct x.
  destruct(CachedDeclarationSimulation.value_check mode env r calls s cv value out hs(value_frame env cv value hg)ht hr)as[ho[f hf]].
  split;[exact ho|exists f];rewrite SourceCheckerSplit.value_split,hg;exact hf.
Qed.
Theorem pair:forall s cv val out,CSOK mode env s->check r env cv val s=ret(tt,out)->
  CSOK mode env out /\exists fuel,
  checkConstantVal(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv=ret tt /\
  SourceValues.checkValue(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv val=ret tt.
Proof.
  intros s cv val out hs hr;unfold check in hr;apply bind_run in hr as[[][post[hc hv]]].
  destruct(constant s cv post hs hc)as[hp[ht[fc hfc]]];destruct(value post cv val out hp ht hv)as[ho[fv hfv]].
  split;[exact ho|exists(Nat.max fc fv);split].
  - exact(constant_monotone mode fc(Nat.max fc fv)(Nat.le_max_l fc fv)env cv tt hfc).
  - exact(value_monotone mode fv(Nat.max fc fv)(Nat.le_max_r fc fv)env cv val tt hfv).
Qed.
End Simulation.
End CachedCheckedValues.
Print Assumptions CachedCheckedValues.pair.
