(** Actual cached nested-container expansion. Stored lookup scopes and
    instantiated group frames discharge constructor-query prerequisites. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceSpines SourceIndex SourceScopes SourceConstants CachedFireCheck
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBlockQueries CachedBlockPositivity
  NestStoredConstructors NestContainerFrames NestContainerGeometry BlockPositivityRefinement
  CachedNestFieldsSimulation CachedNestConstructorsSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNestContainerSimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI)(ctx:NestCtx)(r:K.Walk)(p:nat->Walk).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Hypothesis calls:CachedNestFieldsSimulation.Walks mode env r p.
Hypothesis mono:forall f g,f<=g->BlockPositivityRefinement.Walks(p f)(p g).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall f g,f<=g->OpsRefines(ops f)(ops g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem frame:forall prog hi us ds np grp st s finalSt out,
  Forall(Frame hi)ds->Forall(fun q=>Frame hi(snd q))grp->CSOK mode env s->
  K.nestFrame ctx(CachedBlockQueries.operations core)(SourceIndex.make env)r prog hi us ds np grp st s=ret(finalSt,out)->
  CSOK mode env out/\exists fuel,nestFrame ctx(ops fuel)env(p fuel)prog hi us ds np grp st=ret finalSt.
Proof.
  intros prog hi us ds np grp st s finalSt out hd hg hs hr;unfold K.nestFrame in hr.
  apply bind_run in hr as[ty[post[hinf hr]]];apply bind_run in hr as[cs[post2[hgroup hr]]].
  apply lift_run in hgroup as[hgroup he];subst post2.
  apply bind_run in hr as[[os st'][final[hctors hr]]];inversion hr;subst finalSt out.
  assert(happ:Frame hi(mkAppN(EConst(fst(List.hd (NAnon,ESort LZero)grp))us)ds)).
  { apply SourceSpines.frame;split;[apply SourceConstants.closed_frame;reflexivity|exact hd]. }
  destruct(CachedFramedCalls.inference mode env core core_calls s hi _ hs happ ty post hinf)as[hp[hty[fi hfi]]].
  destruct(CachedNestConstructorsSimulation.constructors mode env core ctx(fun _=>r)(fun f _=>p f)core_calls
    (fun _=>calls)(fun f g h _=>mono f g h)cs
    (rev(map(fun q=>mkNestHole(mkNestKey(fst q)us ds)hi)grp)++prog)
    (hi+length grp)us ds(map fst grp)(mapIdx(fun i q=>EFVar(hi+i)(snd q))grp)st post os st' final
    (NestStoredConstructors.group env ctx scopes lookup(map fst grp)np cs hgroup)
    (NestContainerGeometry.mapped_length hi grp)(NestContainerGeometry.images hi grp ds hd hg)hp hctors)
    as[ho[hn[fc hfc]]].
  split;[exact ho|exists(Nat.max fi fc)];unfold nestFrame.
  change(opInfer(ops fi)env hi(mkAppN(EConst(fst(List.hd (NAnon,ESort LZero)grp))us)ds)=ret ty)in hfi.
  rewrite(infer_refines _ _(ops_mono fi(Nat.max fi fc)ltac:(lia))env hi _ ty hfi);cbn[bind ret].
  rewrite hgroup;cbn[bind ret].
  pose proof(BlockPositivityRefinement.ctors(ops fc)(ops(Nat.max fi fc))(ops_mono fc(Nat.max fi fc)ltac:(lia))ctx env
    (fun _=>p fc)(fun _=>p(Nat.max fi fc))(fun _=>mono fc(Nat.max fi fc)ltac:(lia))
    (rev(map(fun q=>mkNestHole(mkNestKey(fst q)us ds)hi)grp)++prog)(hi+length grp)us ds(map fst grp)
    (mapIdx(fun i q=>EFVar(hi+i)(snd q))grp)cs st(os,st')hfc)as hf.
  rewrite hf;reflexivity.
Qed.
Theorem new:forall prog kb name us ds np cty st s kind finalSt out,
  Forall(Frame(hiAt ctx(length(nestWalkStack ctx prog ds))))ds->
  Frame(hiAt ctx(length(nestWalkStack ctx prog ds)))cty->CSOK mode env s->
  K.nestContNew ctx(CachedBlockQueries.operations core)(SourceIndex.make env)r prog kb name us ds np cty st s=ret((kind,finalSt),out)->
  CSOK mode env out/\exists fuel,nestContNew ctx(ops fuel)env(p fuel)prog kb name us ds np cty st=ret(kind,finalSt).
Proof.
  intros prog kb name us ds np cty st s kind finalSt out hd ht hs hr;unfold K.nestContNew in hr.
  apply bind_run in hr as[grp[post[hgroup hr]]];apply lift_run in hgroup as[hgroup he];subst post.
  apply bind_run in hr as[st'[final[hframe hr]]];inversion hr;subst kind finalSt out.
  pose proof(NestContainerFrames.grow env ctx scopes lookup(nestFrameMates ctx name)
    (hiAt ctx(length(nestWalkStack ctx prog ds)))us ds[(name,cty)]grp hd ltac:(constructor;[exact ht|constructor])hgroup)as hg.
  destruct(frame(nestWalkStack ctx prog ds)(hiAt ctx(length(nestWalkStack ctx prog ds)))us ds np grp _ s st' final hd hg hs hframe)as[ho[f hf]].
  split;[exact ho|exists f];unfold nestContNew;rewrite hgroup;cbn[bind ret];rewrite hf;reflexivity.
Qed.
Theorem key:forall prog kb name us ds np cty st s kind finalSt out,
  Forall(Frame(hiAt ctx(length(nestWalkStack ctx prog ds))))ds->
  Frame(hiAt ctx(length(nestWalkStack ctx prog ds)))cty->CSOK mode env s->
  K.nestContKey ctx(CachedBlockQueries.operations core)(SourceIndex.make env)r prog kb name us ds np cty st s=ret((kind,finalSt),out)->
  CSOK mode env out/\exists fuel,nestContKey ctx(ops fuel)env(p fuel)prog kb name us ds np cty st=ret(kind,finalSt).
Proof.
  intros prog kb name us ds np cty st s kind finalSt out hd ht hs hr;unfold K.nestContKey in hr.
  unfold nestContKey;destruct(existsb _ _)eqn:ha;[discriminate|].
  destruct(andb _ _)eqn:hk.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - exact(new prog kb name us ds np cty st s kind finalSt out hd ht hs hr).
Qed.
Theorem cont:forall prog dep kb name us args st s kind finalSt out,
  Forall(Frame dep)args->CSOK mode env s->
  K.nestCont ctx(CachedBlockQueries.operations core)(SourceIndex.make env)r prog kb name us args st s=ret((kind,finalSt),out)->
  CSOK mode env out/\exists fuel,nestCont ctx(ops fuel)env(p fuel)prog kb name us args st=ret(kind,finalSt).
Proof.
  intros prog dep kb name us args st s kind finalSt out hargs hs hr;unfold K.nestCont in hr.
  apply bind_run in hr as[[np cs][post[hc hr]]];apply lift_run in hc as[hc he];subst post.
  apply bind_run in hr as[[][post[ho hr]]];apply lift_run in ho as[ho he];subst post.
  apply bind_run in hr as[[][post[hq hr]]];apply lift_run in hq as[hq he];subst post.
  apply bind_run in hr as[[][post[hl hr]]];apply lift_run in hl as[hl he];subst post.
  apply bind_run in hr as[[ni ty][post[hi hr]]];apply lift_run in hi as[hi he];subst post.
  apply bind_run in hr as[[][post[ha hr]]];apply lift_run in ha as[ha he];subst post.
  cbn[fst snd]in ho,hl,hi,ha,hr.
  pose proof hl as hguard;apply guard_ok in hguard as[hguard _].
  pose proof(NestContainerFrames.range_guard dep(hiAt ctx(length prog))(firstn np args)
    (CachedFireCheck.take_frames dep args hargs np)hguard)as hds.
  pose proof(NestContainerGeometry.parameters ctx prog(firstn np args)hds)as hwp.
  pose proof(NestContainerGeometry.instantiate env ctx scopes lookup(hiAt ctx(length prog))
    (hiAt ctx(length(nestWalkStack ctx prog(firstn np args))))(mkNestKey name us(firstn np args))ni ty hwp hi)as hty.
  destruct(key prog kb name us(firstn np args)np ty st s kind finalSt out hwp hty hs hr)as[hout[f hf]].
  split;[exact hout|exists f];unfold nestCont;rewrite hc;cbn[bind ret fst snd].
  rewrite ho;cbn[bind ret];rewrite hq;cbn[bind ret];rewrite hl;cbn[bind ret];rewrite hi;cbn[bind ret fst snd];rewrite ha;cbn[bind ret];exact hf.
Qed.
End Simulation.
End CachedNestContainerSimulation.
Print Assumptions CachedNestContainerSimulation.frame.
Print Assumptions CachedNestContainerSimulation.new.
Print Assumptions CachedNestContainerSimulation.cont.
