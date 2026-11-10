(** Actual positivity-table attachment to recursor classes uses the
    guarded canonical comparisons, retaining backed cache states. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame ClassOpenersFrames
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBlockRecCheck
  CachedBlockQueries CachedClassComparisonSimulation BlockClassRefinement BlockGeneratedRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassNormalsSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI)(tys:list Expr).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis types:Forall(Frame 0)tys.
Theorem entries:forall es s p pfvs us ds ctors value out,CSOK mode env s->Forall(Frame(length pfvs))pfvs->
  K.targetMajorNfs(CachedBlockQueries.operations r)(SourceIndex.make env)p tys pfvs us ds ctors es s=ret(value,out)->
  CSOK mode env out/\exists fuel,targetMajorNfs(ops mode fuel)env p tys pfvs us ds ctors es=ret value.
Proof.
  intro es;induction es as[|e es ih];intros s p pfvs us ds ctors value out hs hp hr;cbn[K.targetMajorNfs]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[rest[post[hrest hr]]].
    destruct(ih s p pfvs us ds ctors rest post hs hp hrest)as[hpost[f hf]].
    destruct(existsb(fun c=>Name_eqb(cv_name(fst c))(nfCtor e))ctors)eqn:hname.
    + apply bind_run in hr as[ok[final[hmatch hr]]];inversion hr;subst value out.
      destruct(CachedClassComparisonSimulation.class_match mode env r calls post p tys pfvs us ds(nfLevels e)(nfArgs e)ok final
        hpost hp(ClassOpenersFrames.types_at tys(length pfvs)types)hmatch)as[ho[g hg]].
      split;[exact ho|exists(Nat.max f g)];cbn[targetMajorNfs].
      rewrite(BlockClassRefinement.normals(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))env p tys pfvs us ds ctors es rest hf);cbn[bind ret].
      rewrite hname,(BlockClassRefinement.class_match(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))env p tys pfvs us ds(nfLevels e)(nfArgs e)ok hg);reflexivity.
    + inversion hr;subst value out;split;[exact hpost|exists f];cbn[targetMajorNfs];rewrite hf;cbn[bind ret];rewrite hname;reflexivity.
Qed.
Theorem classes:forall ms s p table value out,CSOK mode env s->Forall ClassOpenersFrames.Opened ms->
  K.classesNfs(CachedBlockQueries.operations r)(SourceIndex.make env)p tys table ms s=ret(value,out)->
  CSOK mode env out/\Forall ClassOpenersFrames.Opened value/\exists fuel,classesNfs(ops mode fuel)env p tys table ms=ret value.
Proof.
  intro ms;induction ms as[|m ms ih];intros s p table value out hs hm hr;cbn[K.classesNfs]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - inversion hm as[|a rest ha ht];subst.
    apply bind_run in hr as[es[post[he hr]]];apply bind_run in hr as[rest[final[htail hr]]];inversion hr;subst value out.
    destruct(entries table s p(majorOpeners m)(majorLevels m)(majorArgs m)(majorCtors m)es post hs ha he)as[hp[f hf]].
    destruct(ih post p table rest final hp ht htail)as[ho[hopened[g hg]]].
    split;[exact ho|split;[constructor;assumption|exists(Nat.max f g)]];cbn[classesNfs].
    rewrite(BlockClassRefinement.normals(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))env p tys _ _ _ _ table es hf);cbn[bind ret].
    rewrite(BlockGeneratedRefinement.class_normals(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))ms env p tys table rest hg);reflexivity.
Qed.
End Simulation.
End CachedClassNormalsSimulation.
Print Assumptions CachedClassNormalsSimulation.classes.
