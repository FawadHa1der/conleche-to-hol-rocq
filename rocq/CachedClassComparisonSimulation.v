(** Actual cached class-parameter comparison, including false answers.
    Guarded canonicalization supplies all three core-query frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck LevelCompare
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame HoleBindingSyntax
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBlockOps
  CachedBlockRecCheck CachedBlockQueries ClassComparisonFrames BlockClassRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassComparisonSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel UniverseCompare.isEquivList.
Lemma monotone:forall mode f g,f<=g->forall env d absM pfvs xs ys,
  Refines(targetParamsDefEq(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env d absM pfvs xs ys)
    (targetParamsDefEq(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env d absM pfvs xs ys).
Proof. intros;apply BlockClassRefinement.params,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem params:forall xs ys s d absM pfvs answer out,CSOK mode env s->Forall(Frame d)pfvs->
  (forall e,Frame d e->Frame d(absM e))->
  K.targetParamsDefEq(CachedBlockQueries.operations r)(SourceIndex.make env)d absM pfvs xs ys s=ret(answer,out)->
  CSOK mode env out/\exists fuel,
    targetParamsDefEq(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d absM pfvs xs ys=ret answer.
Proof.
  intro xs;induction xs as[|x xs ih];intros[|y ys]s d absM pfvs answer out hs hp habs hr;cbn[K.targetParamsDefEq]in hr;
    try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct((bvarBound x=?0)&&(bvarBound y=?0)&&(fvarRange x<=?length pfvs)&&(fvarRange y<=?length pfvs))eqn:hguard.
  - pose proof hguard as hb;repeat rewrite andb_true_iff in hb;destruct hb as[[[hbx hby]hrx]hry].
    apply Nat.eqb_eq in hbx,hby;apply Nat.leb_le in hrx,hry.
    pose proof(habs _ (ClassComparisonFrames.canonical x pfvs d hp hrx hbx))as hfx.
    pose proof(habs _ (ClassComparisonFrames.canonical y pfvs d hp hry hby))as hfy.
    destruct(exprEq(absM(targetCanonParams pfvs x))(absM(targetCanonParams pfvs y)))eqn:heq.
    + destruct(ih ys s d absM pfvs answer out hs hp habs hr)as[ho[f hf]];split;[exact ho|exists f].
      cbn[targetParamsDefEq];rewrite hguard,heq;exact hf.
    + apply bind_run in hr as[tx[sx[hx hr]]];apply bind_run in hr as[ty[sy[hy hr]]];apply bind_run in hr as[ok[sz[hz hr]]].
      destruct(CachedFramedCalls.inference mode env r calls s d _ hs hfx tx sx hx)as[hsx[_[fx hpx]]].
      destruct(CachedFramedCalls.inference mode env r calls sx d _ hsx hfy ty sy hy)as[hsy[_[fy hpy]]].
      destruct(CachedFramedCalls.comparison mode env r calls sy d _ _ hsy hfx hfy ok sz hz)as[hsz[fz hpz]].
      set(q:=Nat.max fx(Nat.max fy fz)).
      change(CoreReduction.infer(CoreKnot.pureKnot mode fx)env d(absM(targetCanonParams pfvs x))=ret tx)in hpx.
      change(CoreReduction.infer(CoreKnot.pureKnot mode fy)env d(absM(targetCanonParams pfvs y))=ret ty)in hpy.
      pose proof(full_refines _ _(CoreFuelMonotonicity.all_slots fx q ltac:(unfold q;lia)mode)env d _ tx hpx)as hqx.
      pose proof(full_refines _ _(CoreFuelMonotonicity.all_slots fy q ltac:(unfold q;lia)mode)env d _ ty hpy)as hqy.
      pose proof(equal_refines _ _(CoreFuelMonotonicity.all_slots fz q ltac:(unfold q;lia)mode)env d _ _ ok hpz)as hqz.
      destruct ok.
      * destruct(ih ys sz d absM pfvs answer out hsz hp habs hr)as[ho[f hf]];split;[exact ho|exists(Nat.max q f)].
        cbn[targetParamsDefEq];rewrite hguard,heq;cbn[CoreReduction.checkerOps opInfer opDefEq].
        rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots q(Nat.max q f)ltac:(lia)mode)env d _ tx hqx);cbn[bind ret].
        rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots q(Nat.max q f)ltac:(lia)mode)env d _ ty hqy);cbn[bind ret].
        rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots q(Nat.max q f)ltac:(lia)mode)env d _ _ true hqz);cbn[bind ret].
        exact(monotone mode f(Nat.max q f)ltac:(lia)env d absM pfvs xs ys answer hf).
      * inversion hr;subst answer out;split;[exact hsz|exists q].
        cbn[targetParamsDefEq];rewrite hguard,heq;cbn[CoreReduction.checkerOps opInfer opDefEq].
        rewrite hqx;cbn[bind ret];rewrite hqy;cbn[bind ret];rewrite hqz;reflexivity.
  - inversion hr;subst answer out;split;[exact hs|exists 0];cbn[targetParamsDefEq];rewrite hguard;reflexivity.
Qed.
Theorem class_match:forall s p tys pfvs us ds vs es answer out,
  CSOK mode env s->Forall(Frame(length pfvs))pfvs->Forall(Frame(length pfvs))tys->
  K.targetClassMatch(CachedBlockQueries.operations r)(SourceIndex.make env)p tys pfvs us ds vs es s=ret(answer,out)->
  CSOK mode env out/\exists fuel,
    targetClassMatch(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env p tys pfvs us ds vs es=ret answer.
Proof.
  intros s p tys pfvs us ds vs es answer out hs hp ht hr;unfold K.targetClassMatch in hr;unfold targetClassMatch.
  destruct(UniverseCompare.isEquivList us vs)as[[]|];try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  apply(params ds es s(length pfvs+length tys)_ pfvs answer out hs);[| |exact hr].
  - eapply Forall_impl;[|exact hp];intros e he;apply(HoleBindingSyntax.frame_mono(length pfvs));[lia|exact he].
  - intros e he;apply ClassComparisonFrames.abstract;[apply ClassComparisonFrames.holes;exact ht|exact he].
Qed.
End Simulation.
End CachedClassComparisonSimulation.
Print Assumptions CachedClassComparisonSimulation.class_match.
