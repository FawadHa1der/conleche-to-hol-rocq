(** Actual shared-cache former checks supply checked output frames and
    one common finite pure run, for a member and for the whole member list. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedCheckedValues
  CachedBlockInstall CachedBlockQueries CachedFormerNormalization BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFormerChecks.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma sum_monotone:forall mode f g,f<=g->forall env cv n cv0,
  Refines(checkSumTele(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env cv n cv0)
    (checkSumTele(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env cv n cv0).
Proof. intros;apply BlockStageRefinement.sum,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Lemma tele_monotone:forall mode f g,f<=g->forall env np ms,
  Refines(checkBlockTele(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env np ms)
    (checkBlockTele(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env np ms).
Proof. intros;apply BlockStageRefinement.tele,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Lemma teles_monotone:forall mode f g,f<=g->forall env np ms,
  Refines(checkBlockTeles(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env np ms)
    (checkBlockTeles(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env np ms).
Proof. intros;apply BlockStageRefinement.teles,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem tele:forall s np ms cv u out,CSOK mode env s->
  K.checkBlockTele(CachedBlockQueries.operations r)(SourceIndex.make env)np ms s=ret((cv,u),out)->
  CSOK mode env out /\Frame 0(cv_type cv) /\exists fuel,
    checkBlockTele(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env np ms=ret(cv,u).
Proof.
  intros s np ms cv u out hs hr;unfold K.checkBlockTele in hr.
  apply bind_run in hr as[[][post[hc hr]]];apply bind_run in hr as[[cv' v][post'[ht hr]]].
  apply bind_run in hr as[[bs body][post''[hb hr]]];apply lift_run in hb as[hb he];subst post'';apply unwrap_ok in hb.
  cbn[fst snd]in hr,hb;destruct body;try discriminate.
  apply bind_run in hr as[[][final[hg hr]]];apply lift_run in hg as[hg he];subst final.
  apply guard_ok in hg as[hg _];inversion hr;subst cv u out.
  rewrite CachedBlockQueries.pure_environment in hc.
  destruct(CachedCheckedValues.constant mode env r calls s _ post hs hc)as[hp[hcframe[f hf]]].
  destruct(CachedFormerNormalization.sum mode env r calls post _ _ _ cv' v post' hp hcframe ht)as[ho[hframe[g hgs]]].
  split;[exact ho|split;[exact hframe|exists(Nat.max f g)]];unfold checkBlockTele.
  rewrite(CachedCheckedValues.constant_monotone mode f(Nat.max f g)(Nat.le_max_l f g)env _ tt hf);cbn[bind ret].
  rewrite(sum_monotone mode g(Nat.max f g)(Nat.le_max_r f g)env _ _ _(cv',v)hgs);cbn[bind ret fst snd].
  rewrite hb;cbn[unwrap bind ret fst snd];rewrite hg;reflexivity.
Qed.
Theorem teles:forall ms s np cvs out,CSOK mode env s->
  K.checkBlockTeles(CachedBlockQueries.operations r)(SourceIndex.make env)np ms s=ret(cvs,out)->
  CSOK mode env out /\Forall(fun q=>Frame 0(cv_type(fst q)))cvs /\exists fuel,
    checkBlockTeles(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env np ms=ret cvs.
Proof.
  intro ms;induction ms as[|m ms ih];intros s np cvs out hs hr;cbn[K.checkBlockTeles]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - apply bind_run in hr as[[cv u][post[ht hr]]];apply bind_run in hr as[rest[final[hsr hr]]];inversion hr;subst cvs out.
    destruct(tele s np m cv u post hs ht)as[hp[hframe[f hf]]].
    destruct(ih post np rest final hp hsr)as[ho[hframes[g hg]]].
    split;[exact ho|split;[constructor;assumption|exists(Nat.max f g)]];cbn[checkBlockTeles].
    rewrite(tele_monotone mode f(Nat.max f g)(Nat.le_max_l f g)env np m(cv,u)hf);cbn[bind ret].
    rewrite(teles_monotone mode g(Nat.max f g)(Nat.le_max_r f g)env np ms rest hg);reflexivity.
Qed.
End Simulation.
End CachedFormerChecks.
Print Assumptions CachedFormerChecks.tele.
Print Assumptions CachedFormerChecks.teles.
