(** Actual reverse domain comparisons share cache state and combine their
    finite pure comparison witnesses. Canonical opening supplies the frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceOpenBindings SourceVariableBindings CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedBlockInstall CachedBlockQueries BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedDomainSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition Frames off fvs doms:=forall j a b,nth_error fvs j=Some a->nth_error doms j=Some b->
  Frame(off+j)(fvarTypeD a)/\Frame(off+j)b.
Theorem opened:forall n e fvs tail,Frame 0 e->openPisAtFvars n e 0=Some(fvs,tail)->SourceOpenBindings.Bound fvs.
Proof.
  intros n e fvs tail hf ho.
  assert(hb:SourceOpenBindings.Bound[])by(intros[|i]x hx;discriminate).
  assert(hk:SourceVariableBindings.Known[]e).
  { intros i ty hi;pose proof(proj1(leaf_scoped e 0 i ty(proj1 hf)hi));lia. }
  exact(proj1(SourceOpenBindings.opened n e[]fvs tail ho hb hf hk)).
Qed.
Theorem canonical:forall fvs ps,SourceOpenBindings.Bound fvs->SourceOpenBindings.Bound ps->Frames 0 fvs(map fvarTypeD ps).
Proof.
  intros fvs ps hf hp j a b ha hb;rewrite nth_error_map in hb.
  destruct(nth_error ps j)as[x|]eqn:hx;[|discriminate];inversion hb;subst b.
  destruct(hf j a ha)as[ty[he[ht hk]]];destruct(hp j x hx)as[u[he'[hu hk']]];subst a x;exact(conj ht hu).
Qed.
Lemma monotone:forall mode f g,f<=g->forall env kind off fvs doms n,
  Refines(checkDomsAt(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env kind off fvs doms n)
    (checkDomsAt(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env kind off fvs doms n).
Proof. intros;apply BlockStageRefinement.domains,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem domains:forall n kind off fvs doms s out,CSOK mode env s->Frames off fvs doms->
  K.checkDomsAt(CachedBlockQueries.operations r)(SourceIndex.make env)kind off fvs doms n s=ret(tt,out)->
  CSOK mode env out/\exists fuel,checkDomsAt(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env kind off fvs doms n=ret tt.
Proof.
  intro n;induction n as[|n ih];intros kind off fvs doms s out hs frames hr;cbn[K.checkDomsAt]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[a[post[ha hr]]];apply lift_run in ha as[ha he];subst post;apply unwrap_ok in ha.
    apply bind_run in hr as[b[post[hb hr]]];apply lift_run in hb as[hb he];subst post;apply unwrap_ok in hb.
    apply bind_run in hr as[ok[post[hc hr]]];apply bind_run in hr as[[][post'[hg hr]]];apply lift_run in hg as[hg he];subst post'.
    apply guard_ok in hg as[hg _];subst ok.
    destruct(frames n a b ha hb)as[hfa hfb].
    destruct(CachedFramedCalls.comparison mode env r calls s(off+n)(fvarTypeD a)b hs hfa hfb true post hc)as[hp[f hf]].
    destruct(ih kind off fvs doms post out hp frames hr)as[ho[g ht]].
    split;[exact ho|exists(Nat.max f g)];cbn[checkDomsAt];rewrite ha,hb;cbn[unwrap bind ret].
    change(CoreReduction.defeq(CoreKnot.pureKnot mode f)env(off+n)(fvarTypeD a)b=ret true)in hf.
    cbn[CoreReduction.checkerOps opDefEq];rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots f(Nat.max f g)(Nat.le_max_l f g)mode)env(off+n)(fvarTypeD a)b true hf).
    cbn[bind ret guard];exact(monotone mode g(Nat.max f g)(Nat.le_max_r f g)env kind off fvs doms n tt ht).
Qed.
End Simulation.
End CachedDomainSimulation.
Print Assumptions CachedDomainSimulation.domains.
