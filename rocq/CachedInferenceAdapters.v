(** Successful cached application, projection and let execution is reproduced
    by the original full/IO inference knot. Scope premises are propagated
    through actual intermediate values; error-only projection distinctions
    do not weaken the accepted-result correspondence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreInference CoreKnot
  ResultRefinement CoreFuelMonotonicity SourceFrame SourceReduction SourceSpines SpinalInference
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedPrimitiveSyntax
  CachedBinderSimulation CachedSpineSimulation CachedIndexedInference CachedInferenceBody.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInferenceAdapters.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Lemma pure_body:forall full mode fuel env d e,
  CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode(S fuel)))env d e=
  CoreInference.body full(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d e.
Proof. intros[];reflexivity. Qed.
Lemma view_normal:forall full r env d e,CoreReduction.whnf(SpinalInference.view full r)env d e=CoreReduction.whnf r env d e.
Proof. intros[];reflexivity. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem selected:forall full s d e v out,CSOK mode env s ->Frame d e ->
  CachedInferenceBody.selected full r d e s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
  CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros[]s d e v out hs he hr.
  - exact(CachedFramedCalls.inference mode env r calls s d e hs he v out hr).
  - exact(CachedFramedCalls.inferenceIO mode env r calls s d e hs he v out hr).
Qed.
Theorem application:forall full s d e v out,CSOK mode env s ->Frame d e ->
  CachedInferenceBody.application full r d e s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros full s d e v out hs he hr.
  pose proof(proj1(SourceSpines.frame(getAppArgs e)d(getAppFn e)))as hsplit.
  rewrite mkAppN_getApp in hsplit;destruct(hsplit he)as[hhead hargs].
  destruct(CachedSpineSimulation.application_reproduced mode env r calls full s d(getAppFn e)(getAppArgs e)v out hs hhead hargs hr)as[ho[hv[f hf]]].
  split;[exact ho|exists f];rewrite mkAppN_getApp in hf;exact hf.
Qed.
Theorem projection:forall fe,(forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  forall full s d sn i pe v out,CSOK mode env s ->Frame d pe ->
  CachedInferenceBody.projection full r fe d sn i pe s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d(EProj sn i pe)=ret v.
Proof.
  intros fe lookup full s d sn i pe v out hs he hr;unfold CachedInferenceBody.projection,bindC in hr.
  apply bind_ok in hr as[[te post][hi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[te' post'][hw hr]];cbn[fst snd]in hr.
  unfold CachedInferenceBody.liftResult in hr;apply bind_ok in hr as[T[hp hr]];inversion hr;subst T post'.
  destruct(selected full s d pe te post hs he hi)as[hpost[hte[fi hfi]]].
  destruct(CachedFramedCalls.normal mode env r calls post d te hpost hte te' out hw)as[ho[hwt[fw hfw]]].
  pose proof(proj1(CachedIndexedInference.projection_success fe env lookup sn i pe te' v)hp)as hproj.
  split;[exact ho|exists(S(Nat.max fi fw))];rewrite pure_body;cbn[CoreInference.body].
  rewrite(full_refines _ _(SpinalInference.view_refines full _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fw)(Nat.le_max_l fi fw)mode))env d pe te hfi);cbn[bind ret].
  rewrite view_normal,(normal_refines _ _(CoreFuelMonotonicity.all_slots fw(Nat.max fi fw)(Nat.le_max_r fi fw)mode)env d te te' hfw);exact hproj.
Qed.
Theorem let_value:forall full s d ty value body v out,CSOK mode env s ->Frame d(ELet ty value body) ->
  CachedInferenceBody.letValue full r d ty value body s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d(ELet ty value body)=ret v.
Proof.
  intros full s d ty value body v out hs hf hr;apply SourceReduction.frame_let in hf as[ht[hvalue[hw[hb hl]]]].
  assert(hbody:Frame d(instantiate1 body value 0))by(apply frame_instantiate;assumption).
  destruct full.
  - unfold CachedInferenceBody.letValue,bindC in hr.
    apply bind_ok in hr as[[tty post][hi hr]];cbn[fst snd]in hr.
    apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr.
    apply bind_ok in hr as[[tv post''][hv hr]];cbn[fst snd]in hr.
    apply bind_ok in hr as[[ok post'''][he hr]];cbn[fst snd]in hr;destruct ok;[|discriminate].
    rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd CachedInferenceBody.selected]in hr.
    destruct(CachedFramedCalls.inference mode env r calls s d ty hs ht tty post hi)as[hp[htty[fi hfi]]].
    destruct(CachedBinderSimulation.sort mode env r calls post d tty u post' hp htty hu)as[hp'[fu hfu]].
    destruct(CachedFramedCalls.inference mode env r calls post' d value hp' hvalue tv post'' hv)as[hp''[htv[fv hfv]]].
    destruct(CachedFramedCalls.comparison mode env r calls post'' d tv ty hp'' htv ht true post''' he)as[hp'''[fe hfe]].
    destruct(CachedFramedCalls.inference mode env r calls post''' d(instantiate1 body value 0)hp''' hbody v out hr)as[ho[htout[fb hfb]]].
    set(f:=Nat.max fi(Nat.max fu(Nat.max fv(Nat.max fe fb)))).
    split;[exact ho|exists(S f)];rewrite pure_body;cbn[SpinalInference.view CoreInference.body].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi f ltac:(unfold f;lia)mode)env d ty tty hfi);cbn[bind ret].
    unfold CoreReduction.ensureSort.
    rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu f ltac:(unfold f;lia)mode)env d tty(ESort u)hfu);cbn[bind ret].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fv f ltac:(unfold f;lia)mode)env d value tv hfv);cbn[bind ret].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fe f ltac:(unfold f;lia)mode)env d tv ty true hfe);cbn[guard bind ret].
    exact(full_refines _ _(CoreFuelMonotonicity.all_slots fb f ltac:(unfold f;lia)mode)env d(instantiate1 body value 0)v hfb).
  - unfold CachedInferenceBody.letValue,bindC in hr;rewrite CachedPrimitiveSyntax.inst1_wrapper in hr.
    cbn[bind ret fst snd CachedInferenceBody.selected]in hr.
    destruct(CachedFramedCalls.inferenceIO mode env r calls s d(instantiate1 body value 0)hs hbody v out hr)as[ho[hv[f hf]]].
    split;[exact ho|exists(S f)];exact hf.
Qed.
End Simulation.
End CachedInferenceAdapters.
Print Assumptions CachedInferenceAdapters.projection.
Print Assumptions CachedInferenceAdapters.let_value.
