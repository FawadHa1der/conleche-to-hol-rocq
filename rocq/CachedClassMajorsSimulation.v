(** Stateful class-major validation, including outside-container pins.
    The returned argument frames come from actual canonical class keys. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame ReplacementSpines
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks
  CachedBlockRecCheck CachedBlockQueries CachedPureEffects CachedClassReadEffects
  CachedClassPinsSimulation ClassMajorFrames BlockClassRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassMajorsSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma monotone:forall mode f g,f<=g->forall env p ctors pfvs keys,
  Refines(classMajors(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env p ctors pfvs keys)
    (classMajors(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env p ctors pfvs keys).
Proof. intros;apply BlockClassRefinement.majors,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem majors:forall keys s p ctors pfvs ms out,CSOK mode env s->Forall(Frame(B.bs_nP p))pfvs->
  Forall(fun k=>Forall(Frame(B.bs_nP p))(classArgs k))keys->
  K.classMajors(CachedBlockQueries.operations r)(SourceIndex.make env)p ctors pfvs keys s=ret(ms,out)->
  CSOK mode env out/\Forall(fun m=>Forall(Frame(B.bs_nP p))(majorArgs m))ms/\
  exists fuel,classMajors(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env p ctors pfvs keys=ret ms.
Proof.
  intro keys;induction keys as[|k keys ih];intros s p ctors pfvs ms out hs hp hk hr;cbn[K.classMajors]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - inversion hk as[|a rest ha hrest];subst.
    apply bind_run in hr as[m[post[hmrun hr]]].
    destruct(CachedPureEffects.success _ _ _(CachedClassReadEffects.major env p ctors pfvs pfvs _)s m post hmrun)as[hm he];subst post.
    assert(hargs:Forall(Frame(B.bs_nP p))(getAppArgs(mkAppN(EConst(classInd k)(classLevels k))(classArgs k)))).
    { rewrite ReplacementSpines.getAppArgs_apps;exact ha. }
    pose proof(ClassMajorFrames.arguments env p ctors pfvs pfvs _ m hp hargs hm)as hmf.
    apply bind_run in hr as[[][post[ht hr]]];apply bind_run in hr as[rest[final[hmrest hr]]];inversion hr;subst ms out.
    destruct(CachedClassPinsSimulation.pins mode env r calls s(B.bs_nP p)m post hs hmf ht)as[hpost[f hf]].
    destruct(ih post p ctors pfvs rest final hpost hp hrest hmrest)as[ho[hframes[g hg]]].
    split;[exact ho|split;[constructor;assumption|exists(Nat.max f g)]].
    cbn[classMajors];rewrite hm;cbn[bind ret].
    rewrite(CachedClassPinsSimulation.pins_mono mode f(Nat.max f g)ltac:(lia)env(B.bs_nP p)m tt hf);cbn[bind ret].
    rewrite(monotone mode g(Nat.max f g)ltac:(lia)env p ctors pfvs keys rest hg);reflexivity.
Qed.
End Simulation.
End CachedClassMajorsSimulation.
Print Assumptions CachedClassMajorsSimulation.majors.
