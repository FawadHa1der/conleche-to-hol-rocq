(** Complete cached full and hereditary infer-only inference-body
    simulation. The result is a successful run of the original six-slot
    knot, not merely a model-specific semantic approximation. Recursive
    calls remain scoped induction interfaces until the cached knot closes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreInference CoreKnot
  ResultRefinement CoreFuelMonotonicity SourceFrame SourceReduction SpinalInference CachedState
  CachedInvariant CachedCoreCalls CachedFramedCalls CachedStored CachedStoredEffects CachedPrimitiveSyntax
  CachedBinderSimulation CachedBinderFront CachedIndexedInference CachedInferenceBody CachedInferenceAdapters.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInferenceSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Local Opaque CachedInferenceBody.peelFuel CoreKnot.checkFuel CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem io_lambda:forall s d ty body v out,CSOK mode env s ->Frame d(ELam ty body) ->
  CachedInferenceBody.ioLambda r d ty body s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreReduction.inferIO(CoreKnot.pureKnot mode fuel)env d(ELam ty body)=ret v.
Proof.
  intros s d ty body v out hs hf hr;apply SourceReduction.frame_lam in hf as[ht[hw[hb hl]]].
  unfold CachedInferenceBody.ioLambda,bindC in hr;rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
  apply bind_ok in hr as[[bt post][hi hr]];cbn[fst snd]in hr.
  rewrite CachedPrimitiveSyntax.abstract1_wrapper in hr;inversion hr;subst.
  assert(hopen:Frame(S d)(instantiate1 body(EFVar d ty)0))by(apply frame_open;assumption).
  destruct(CachedFramedCalls.inferenceIO mode env r calls s(S d)(instantiate1 body(EFVar d ty)0)hs hopen bt out hi)as[ho[hbt[f hf]]].
  split;[exact ho|exists(S f)];change
    ((bt'<-CoreReduction.inferIO(CoreKnot.pureKnot mode f)env(S d)(instantiate1 body(EFVar d ty)0);;
      ret(EForall ty(abstract1 bt' d 0)))=ret(EForall ty(abstract1 bt d 0))).
  cbn[unaryCall]in hf;rewrite hf;reflexivity.
Qed.
Theorem io_pi:forall s d ty body v out,CSOK mode env s ->Frame d(EForall ty body) ->
  CachedInferenceBody.ioPi r d ty body s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreReduction.inferIO(CoreKnot.pureKnot mode fuel)env d(EForall ty body)=ret v.
Proof.
  intros s d ty body v out hs hf hr;apply SourceReduction.frame_pi in hf as[ht[hw[hb hl]]].
  unfold CachedInferenceBody.ioPi,bindC in hr.
  apply bind_ok in hr as[[tty post][hi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr.
  rewrite CachedPrimitiveSyntax.inst1_wrapper in hr;cbn[bind ret fst snd]in hr.
  apply bind_ok in hr as[[bt post''][hbi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[bv post'''][hv hr]];cbn[fst snd]in hr;inversion hr;subst.
  assert(hopen:Frame(S d)(instantiate1 body(EFVar d ty)0))by(apply frame_open;assumption).
  destruct(CachedFramedCalls.inferenceIO mode env r calls s d ty hs ht tty post hi)as[hp[htty[fi hfi]]].
  destruct(CachedBinderSimulation.sort mode env r calls post d tty u post' hp htty hu)as[hp'[fu hfu]].
  destruct(CachedFramedCalls.inferenceIO mode env r calls post'(S d)(instantiate1 body(EFVar d ty)0)hp' hopen bt post'' hbi)as[hp''[hbt[fb hfb]]].
  destruct(CachedBinderSimulation.sort mode env r calls post''(S d)bt bv out hp'' hbt hv)as[ho[fv hfv]].
  set(f:=Nat.max fi(Nat.max fu(Nat.max fb fv))).
  split;[exact ho|exists(S f)].
  change(CoreInference.body false(CoreReduction.ioView(CoreKnot.pureKnot mode f))env d(EForall ty body)=ret(ESort(LIMax u bv))).
  cbn[CoreInference.body CoreReduction.ioView CoreReduction.infer].
  rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots fi f ltac:(unfold f;lia)mode)env d ty tty hfi);cbn[bind ret].
  unfold CoreReduction.ensureSort;cbn[CoreReduction.ioView CoreReduction.whnf].
  rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu f ltac:(unfold f;lia)mode)env d tty(ESort u)hfu);cbn[bind ret].
  rewrite(io_refines _ _(CoreFuelMonotonicity.all_slots fb f ltac:(unfold f;lia)mode)env(S d)(instantiate1 body(EFVar d ty)0)bt hfb);cbn[bind ret].
  rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fv f ltac:(unfold f;lia)mode)env(S d)bt(ESort bv)hfv);reflexivity.
Qed.
Variables(fe:SourceIndex.Indexed).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Theorem body:forall full peel s d e v out,CSOK mode env s ->Frame d e ->
  CachedInferenceBody.body full peel r fe d e s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros full peel s d e v out hs hf hr;destruct e.
  - discriminate.
  - cbn[CachedInferenceBody.body]in hr;destruct(Nat.ltb n d)eqn:hi;[|discriminate].
    inversion hr;subst;split;[exact hs|exists 1];rewrite CachedInferenceAdapters.pure_body;cbn[CoreInference.body];rewrite hi;reflexivity.
  - inversion hr;subst;split;[exact hs|exists 1];destruct full;reflexivity.
  - cbn[CachedInferenceBody.body]in hr;rewrite lookup in hr.
    destruct(Env_find env n)as[ci|]eqn:hfind.
    + destruct(Nat.eqb(length l)(length(cv_lparams(toConstantVal ci))))eqn:harity;[|discriminate].
      destruct(CachedStoredEffects.types mode env fe lookup s n l v out hs hr)as[ho htype].
      unfold CachedStored.typeAt in htype;rewrite hfind in htype.
      split;[exact ho|exists 1];rewrite CachedInferenceAdapters.pure_body;cbn[CoreInference.body];rewrite hfind,harity;exact htype.
    + unfold CachedInferenceBody.liftResult,CoreInference.unknownConstError in hr;destruct(Name_eqb n sorryAxName);discriminate.
  - exact(CachedInferenceAdapters.application mode env r calls full s d(EApp e1 e2)v out hs hf hr).
  - cbn[CachedInferenceBody.body]in hr;destruct full.
    + exact(CachedBinderFront.lambda_reproduced mode env r calls peel s d e1 e2 v out hs hf hr).
    + exact(io_lambda s d e1 e2 v out hs hf hr).
  - cbn[CachedInferenceBody.body]in hr;destruct full.
    + exact(CachedBinderFront.pi_reproduced mode env r calls peel s d e1 e2 v out hs hf hr).
    + exact(io_pi s d e1 e2 v out hs hf hr).
  - exact(CachedInferenceAdapters.let_value mode env r calls full s d e1 e2 e3 v out hs hf hr).
  - destruct l;cbn[CachedInferenceBody.body]in hr.
    + pose proof(proj1(CachedIndexedInference.literals fe env lookup))as hg.
      rewrite hg in hr;destruct(CoreLiterals.CoreLiterals.natLitSupported env)eqn:hn;[|discriminate].
      inversion hr;subst;split;[exact hs|exists 1];rewrite CachedInferenceAdapters.pure_body;cbn[CoreInference.body];rewrite hn;reflexivity.
    + pose proof(proj2(CachedIndexedInference.literals fe env lookup))as hg.
      rewrite hg in hr;destruct(CoreLiterals.CoreLiterals.strLitSupported env)eqn:hn;[|discriminate].
      inversion hr;subst;split;[exact hs|exists 1];rewrite CachedInferenceAdapters.pure_body;cbn[CoreInference.body];rewrite hn;reflexivity.
  - exact(CachedInferenceAdapters.projection mode env r calls fe projections full s d n n0 e v out hs hf hr).
Qed.
End Simulation.
End CachedInferenceSimulation.
Print Assumptions CachedInferenceSimulation.body.
