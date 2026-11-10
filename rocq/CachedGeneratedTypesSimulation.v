(** Generated and stream recursor signatures are checked in the actual
    shared cache. Their own declaration guards derive closed query frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame SourceConstants SourceIndex
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedBinderSimulation CachedDeclarationChecks
  CachedCheckedValues CachedGuards CachedBlockRecCheck CachedBlockQueries BlockStageRefinement BlockGeneratedRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGeneratedTypesSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Definition Framed cv:=Frame 0(cv_type cv).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Ltac pure_unit h run:=let post:=fresh "post" in let he:=fresh "he" in
  apply bind_run in run as[[][post[h run]]];apply lift_run in h as[h he];subst post.
Theorem constant:forall s cv out,CSOK mode env s->
  K.classConstOk(CachedBlockQueries.operations r)(SourceIndex.make env)cv s=ret(tt,out)->
  CSOK mode env out/\Framed cv/\exists fuel,classConstOk(ops mode fuel)env cv=ret tt.
Proof.
  intros s cv out hs hr;unfold K.classConstOk in hr;rewrite SourceIndex.make_find,
    (CachedGuards.resolution_corresponds _ env(SourceIndex.make_find env))in hr.
  pure_unit h1 hr;pure_unit h2 hr;pure_unit h3 hr;pure_unit hbound hr;pure_unit hfree hr;pure_unit hlevel hr;pure_unit hresolve hr.
  assert(hframe:Framed cv).
  { apply guard_ok in hbound as[hb _];apply guard_ok in hfree as[hf _];apply negb_true_iff in hf;apply bounded_spec in hb.
    apply SourceConstants.closed_frame;[exact hf|lia]. }
  apply bind_run in hr as[ty[post[hi hr]]];apply bind_run in hr as[u[final[hu hr]]];inversion hr;subst out.
  destruct(CachedFramedCalls.inference mode env r calls s 0(cv_type cv)hs hframe ty post hi)as[hp[hfty[f hf]]].
  destruct(CachedBinderSimulation.sort mode env r calls post 0 ty u final hp hfty hu)as[ho[g hg]].
  split;[exact ho|split;[exact hframe|exists(Nat.max f g)]].
  unfold classConstOk;rewrite h1;cbn[bind ret];rewrite h2;cbn[bind ret];rewrite h3;cbn[bind ret];rewrite hbound;cbn[bind ret].
  rewrite hfree;cbn[bind ret];rewrite hlevel;cbn[bind ret];rewrite hresolve;cbn[bind ret].
  unfold ops;cbn[CoreReduction.checkerOps opInfer opEnsureSort].
  change(CoreReduction.infer(CoreKnot.pureKnot mode f)env 0(cv_type cv)=ret ty)in hf.
  rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots f(Nat.max f g)ltac:(lia)mode)env 0 _ ty hf);cbn[bind ret].
  unfold CoreReduction.ensureSort;rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots g(Nat.max f g)ltac:(lia)mode)env 0 ty(ESort u)hg);reflexivity.
Qed.
Theorem stream:forall rcs s cvs out,CSOK mode env s->
  K.classStreamRecs(CachedBlockQueries.operations r)(SourceIndex.make env)rcs s=ret(cvs,out)->
  CSOK mode env out/\Forall Framed cvs/\exists fuel,classStreamRecs(ops mode fuel)env rcs=ret cvs.
Proof.
  intro rcs;induction rcs as[|rc rcs ih];intros s cvs out hs hr;cbn[K.classStreamRecs]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - apply bind_run in hr as[[][post[hc hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst cvs out.
    rewrite CachedBlockQueries.pure_environment in hc.
    destruct(CachedCheckedValues.constant mode env r calls s(B.rs_cvR rc)post hs hc)as[hp[hframe[f hf]]].
    destruct(ih post rest final hp ht)as[ho[hframes[g hg]]].
    split;[exact ho|split;[constructor;assumption|exists(Nat.max f g)]];cbn[classStreamRecs].
    rewrite(BlockStageRefinement.constant(ops mode f)(ops mode(Nat.max f g))(ops_mono mode f(Nat.max f g)ltac:(lia))env(B.rs_cvR rc)tt hf);cbn[bind ret].
    rewrite(BlockGeneratedRefinement.stream(ops mode g)(ops mode(Nat.max f g))(ops_mono mode g(Nat.max f g)ltac:(lia))rcs env rest hg);reflexivity.
Qed.
Theorem rec_type:forall s g k rc incoming c cv out,CSOK mode env s->Framed incoming->
  K.classRecTyOk(CachedBlockQueries.operations r)(SourceIndex.make env)g k rc incoming c s=ret(cv,out)->
  CSOK mode env out/\Framed cv/\exists fuel,classRecTyOk(ops mode fuel)env g k rc incoming c=ret cv.
Proof.
  intros s g k rc incoming c cv out hs hin hr;unfold K.classRecTyOk in hr;pure_unit hmember hr;pure_unit hshape hr.
  apply bind_run in hr as[ty[post[hty hr]]];apply lift_run in hty as[hty he];subst post.
  apply bind_run in hr as[[][post[hc hr]]];apply bind_run in hr as[ok[final[heq hr]]];pure_unit hguard hr;inversion hr;subst cv out.
  destruct(constant s(mkConstantVal(cv_name(B.rs_cvR rc))(cv_lparams(B.rs_cvR rc))ty)post hs hc)as[hp[hgen[f hf]]].
  destruct(CachedFramedCalls.comparison mode env r calls post 0(cv_type incoming)ty hp hin hgen ok final heq)as[ho[gFuel hg]].
  split;[exact ho|split;[exact hgen|exists(Nat.max f gFuel)]].
  unfold classRecTyOk;rewrite hmember;cbn[bind ret];rewrite hshape;cbn[bind ret];rewrite hty;cbn[bind ret].
  rewrite(BlockGeneratedRefinement.constant(ops mode f)(ops mode(Nat.max f gFuel))(ops_mono mode f(Nat.max f gFuel)ltac:(lia))env _ tt hf);cbn[bind ret].
  unfold ops;cbn[CoreReduction.checkerOps opDefEq cv_type].
  rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots gFuel(Nat.max f gFuel)ltac:(lia)mode)env 0 _ _ ok hg);cbn[bind ret];rewrite hguard;reflexivity.
Qed.
Theorem rec_types:forall rcs incoming cs s g k cvs out,CSOK mode env s->Forall Framed incoming->
  K.classRecTysOk(CachedBlockQueries.operations r)(SourceIndex.make env)g k rcs incoming cs s=ret(cvs,out)->
  CSOK mode env out/\Forall Framed cvs/\exists fuel,classRecTysOk(ops mode fuel)env g k rcs incoming cs=ret cvs.
Proof.
  intro rcs;induction rcs as[|rc rcs ih];intros[|cv incoming][|c cs]s g k cvs out hs hin hr;cbn[K.classRecTysOk]in hr;
    try discriminate;try(inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]]).
  inversion hin as[|a rest ha hrest];subst.
  apply bind_run in hr as[x[post[hx hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst cvs out.
  destruct(rec_type s g k rc cv c x post hs ha hx)as[hp[hframe[f hf]]].
  destruct(ih incoming cs post g k rest final hp hrest ht)as[ho[hframes[ft hft]]].
  split;[exact ho|split;[constructor;assumption|exists(Nat.max f ft)]];cbn[classRecTysOk].
  rewrite(BlockGeneratedRefinement.rec_type(ops mode f)(ops mode(Nat.max f ft))(ops_mono mode f(Nat.max f ft)ltac:(lia))env g k rc cv c x hf);cbn[bind ret].
  rewrite(BlockGeneratedRefinement.rec_types(ops mode ft)(ops mode(Nat.max f ft))(ops_mono mode ft(Nat.max f ft)ltac:(lia))rcs env g k incoming cs rest hft);reflexivity.
Qed.
End Simulation.
End CachedGeneratedTypesSimulation.
Print Assumptions CachedGeneratedTypesSimulation.rec_types.
