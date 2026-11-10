(** Actual cached outside-class pin checks preserve the backed cache and
    replay with one finite pure fuel, using canonical argument frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame SourceSpines
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks
  CachedBlockOps CachedBlockRecCheck CachedBlockQueries BlockClassRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedClassPinsSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma types_mono:forall mode f g,f<=g->forall env d xs,
  Refines(targetPinTys(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env d xs)
    (targetPinTys(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env d xs).
Proof. intros;apply BlockClassRefinement.pin_types,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Lemma pins_mono:forall mode f g,f<=g->forall env d m,
  Refines(targetMajorPins(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env d m)
    (targetMajorPins(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env d m).
Proof. intros;apply BlockClassRefinement.pins,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem types:forall xs s d out,CSOK mode env s->Forall(Frame d)xs->
  K.targetPinTys(CachedBlockQueries.operations r)(SourceIndex.make env)d xs s=ret(tt,out)->
  CSOK mode env out/\exists fuel,targetPinTys(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d xs=ret tt.
Proof.
  intro xs;induction xs as[|x xs ih];intros s d out hs hx hr;cbn[K.targetPinTys]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hx as[|a rest ha hrest];subst.
    apply bind_run in hr as[ty[post[ht hr]]].
    destruct(CachedFramedCalls.inference mode env r calls s d x hs ha ty post ht)as[hp[_[f hf]]].
    destruct(ih post d out hp hrest hr)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[targetPinTys CoreReduction.checkerOps opInfer].
    change(CoreReduction.infer(CoreKnot.pureKnot mode f)env d x=ret ty)in hf.
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots f(Nat.max f g)ltac:(lia)mode)env d x ty hf);cbn[bind ret].
    exact(types_mono mode g(Nat.max f g)ltac:(lia)env d xs tt hg).
Qed.
Theorem pins:forall s d m out,CSOK mode env s->Forall(Frame d)(majorArgs m)->
  K.targetMajorPins(CachedBlockQueries.operations r)(SourceIndex.make env)d m s=ret(tt,out)->
  CSOK mode env out/\exists fuel,targetMajorPins(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d m=ret tt.
Proof.
  intros s d m out hs ha hr;unfold K.targetMajorPins in hr;unfold targetMajorPins;destruct(majorMember m).
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[[][post[ht hr]]];apply bind_run in hr as[ty[final[hi hr]]];inversion hr;subst out.
    destruct(types(majorArgs m)s d post hs ha ht)as[hp[f hf]].
    assert(happ:Frame d(mkAppN(EConst(majorInd m)(majorLevels m))(majorArgs m))).
    { apply SourceSpines.frame;split;[split;[reflexivity|split;[reflexivity|intros leaf hl;contradiction]]|exact ha]. }
    destruct(CachedFramedCalls.inference mode env r calls post d _ hp happ ty final hi)as[ho[_[g hg]]].
    split;[exact ho|exists(Nat.max f g)].
    rewrite(types_mono mode f(Nat.max f g)ltac:(lia)env d(majorArgs m)tt hf);cbn[bind ret CoreReduction.checkerOps opInfer].
    change(CoreReduction.infer(CoreKnot.pureKnot mode g)env d(mkAppN(EConst(majorInd m)(majorLevels m))(majorArgs m))=ret ty)in hg.
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots g(Nat.max f g)ltac:(lia)mode)env d _ ty hg);reflexivity.
Qed.
End Simulation.
End CachedClassPinsSimulation.
Print Assumptions CachedClassPinsSimulation.pins.
