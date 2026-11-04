(** Successful shared-state declaration checks reproduce a single finite
    pure run. The common fuel is constructed from the actual successful
    memoized query witnesses, with no fixed-fuel equivalence assumption. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceCheckerSplit CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedBinderSimulation
  CachedDeclarationChecks.
Unset Implicit Arguments.
Module CachedDeclarationSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma type_monotone:forall mode f g,f<=g->forall env cv,
  Refines(typePure(CoreKnot.pureKnot mode f)env cv)(typePure(CoreKnot.pureKnot mode g)env cv).
Proof.
  intros mode f g h env cv;unfold typePure;apply bind_refines.
  - apply full_refines,CoreFuelMonotonicity.all_slots;exact h.
  - intro T;unfold CoreReduction.ensureSort;apply bind_refines;[apply normal_refines,CoreFuelMonotonicity.all_slots;exact h|intro;apply reflexive].
Qed.
Lemma value_monotone:forall mode f g,f<=g->forall env cv value,
  Refines(SourceCheckerSplit.valueCheck(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env cv value)
    (SourceCheckerSplit.valueCheck(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env cv value).
Proof.
  intros mode f g h env cv value;unfold SourceCheckerSplit.valueCheck;apply bind_refines.
  - apply full_refines,CoreFuelMonotonicity.all_slots;exact h.
  - intro T;apply bind_refines;[apply equal_refines,CoreFuelMonotonicity.all_slots;exact h|intro;apply reflexive].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem type_check:forall s cv u out,CSOK mode env s->Frame 0(cv_type cv)->typeI r cv s=ret(u,out)->
  CSOK mode env out /\exists fuel,typePure(CoreKnot.pureKnot mode fuel)env cv=ret u.
Proof.
  intros s cv u out hs ht hr;unfold typeI in hr;apply bind_run in hr as[st[post[hi hu]]].
  destruct(CachedFramedCalls.inference mode env r calls s 0(cv_type cv)hs ht st post hi)as[hp[hst[fi hfi]]].
  destruct(CachedBinderSimulation.sort mode env r calls post 0 st u out hp hst hu)as[ho[fu hfu]].
  split;[exact ho|exists(Nat.max fi fu)];unfold typePure.
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fu)(Nat.le_max_l fi fu)mode)env 0(cv_type cv)st hfi);cbn[bind ret].
  unfold CoreReduction.ensureSort;rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max fi fu)(Nat.le_max_r fi fu)mode)env 0 st(ESort u)hfu);reflexivity.
Qed.
Theorem value_check:forall s cv value out,CSOK mode env s->Frame 0 value->Frame 0(cv_type cv)->
  valueI r cv value s=ret(tt,out)->CSOK mode env out /\exists fuel,
  SourceCheckerSplit.valueCheck(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv value=ret tt.
Proof.
  intros s cv value out hs hv ht hr;unfold valueI in hr;apply bind_run in hr as[vt[post[hi hr]]];apply bind_run in hr as[ok[post'[he hr]]].
  apply lift_run in hr as[hg hout];subst post';apply guard_ok in hg as[-> _].
  destruct(CachedFramedCalls.inference mode env r calls s 0 value hs hv vt post hi)as[hp[hvt[fi hfi]]].
  destruct(CachedFramedCalls.comparison mode env r calls post 0 vt(cv_type cv)hp hvt ht true out he)as[ho[fe hfe]].
  split;[exact ho|exists(Nat.max fi fe)];unfold SourceCheckerSplit.valueCheck;cbn[CoreReduction.checkerOps opInfer opDefEq].
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fe)(Nat.le_max_l fi fe)mode)env 0 value vt hfi);cbn[bind ret].
  rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fe(Nat.max fi fe)(Nat.le_max_r fi fe)mode)env 0 vt(cv_type cv)true hfe);reflexivity.
Qed.
Theorem group:forall s g out,CSOK mode env s->Frame 0(SourceCheckerSplit.header g).(cv_type)->Frame 0(SourceCheckerSplit.value g)->
  groupI r env g s=ret(tt,out)->CSOK mode env out /\exists fuel,
  SourceCheckerSplit.checkValueGroup(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env g=ret tt.
Proof.
  intros s g out hs ht hv hr;unfold groupI in hr;apply bind_run in hr as[u[post[hu hr]]];apply bind_run in hr as[x[post'[hg hr]]].
  apply lift_run in hg as[hg ->];destruct(type_check s(SourceCheckerSplit.header g)u post hs ht hu)as[hp[ft hft]].
  destruct(value_check post(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)out hp hv ht hr)as[ho[fv hfv]].
  split;[exact ho|exists(Nat.max ft fv)];rewrite group_reference.
  rewrite(type_monotone mode ft(Nat.max ft fv)(Nat.le_max_l ft fv)env(SourceCheckerSplit.header g)u hft);cbn[bind ret].
  rewrite hg;cbn[bind ret];exact(value_monotone mode fv(Nat.max ft fv)(Nat.le_max_r ft fv)env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)tt hfv).
Qed.
End Simulation.
End CachedDeclarationSimulation.
Print Assumptions CachedDeclarationSimulation.group.
