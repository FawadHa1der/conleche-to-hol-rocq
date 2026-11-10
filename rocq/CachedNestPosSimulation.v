(** Complete actual cached positivity recursion. Nested expansion uses
    stored scopes; each successful walk retains a framed normal form and
    replays at a single finite pure-knot fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceReduction SourceIndex SourceScopes
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedIotaLists CachedDeclarationChecks CachedBlockQueries CachedBlockPositivity BlockPositivityRefinement
  CachedNestFieldsSimulation CachedNestContainerSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNestPosSimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI)(ctx:NestCtx).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall f g,f<=g->OpsRefines(ops f)(ops g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Lemma mono:forall n f g,f<=g->BlockPositivityRefinement.Walks(nestPos(ops f)env ctx n)(nestPos(ops g)env ctx n).
Proof. intros;apply BlockPositivityRefinement.pos,ops_mono;assumption. Qed.
Lemma whnf_run:forall f g,f<=g->forall d e w,
  CoreReduction.whnf(CoreKnot.pureKnot mode f)env d e=ret w->opWhnf(ops g)env d e=ret w.
Proof. intros f g h d e w hr;exact(normal_refines _ _(CoreFuelMonotonicity.all_slots f g h mode)env d e w hr). Qed.
Theorem walk:forall n,CachedNestFieldsSimulation.Walks mode env
  (K.nestPos(CachedBlockQueries.operations core)(SourceIndex.make env)ctx n)
  (fun f=>nestPos(ops f)env ctx n).
Proof.
  intro n;induction n as[|n ih];intros prog dep kb e st s kind normal st' out hs he hr;cbn[K.nestPos]in hr;[discriminate|].
  apply bind_run in hr as[w[post[hw hr]]].
  destruct(CachedFramedCalls.normal mode env core core_calls s dep e hs he w post hw)as[hp[hframe[fw hfw]]].
  change(CoreReduction.whnf(CoreKnot.pureKnot mode fw)env dep e=ret w)in hfw.
  destruct(negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w))eqn:hocc.
  - inversion hr;subst kind normal st' out;split;[exact hp|split].
    + destruct(nestOcc _ _ _ e);assumption.
    + exists fw;cbn[nestPos];rewrite(whnf_run fw fw ltac:(lia)dep e w hfw);cbn[bind ret];rewrite hocc;reflexivity.
  - destruct w;cbn[getAppFn]in hr;try discriminate.
    + apply bind_run in hr as[h[post2[hh hr]]];apply lift_run in hh as[hh hp2];subst post2.
      apply bind_run in hr as[[][post2[hg hr]]];apply lift_run in hg as[hg hp2];subst post2;inversion hr;subst kind normal st' out.
      split;[exact hp|split;[exact hframe|exists fw]];cbn[nestPos];rewrite(whnf_run fw fw ltac:(lia)dep e(EFVar n0 w)hfw);cbn[bind ret].
      rewrite hocc;cbn[getAppFn];rewrite hh;cbn[bind ret];rewrite hg;reflexivity.
    + apply bind_run in hr as[[][post2[hg hr]]];apply lift_run in hg as[hg hp2];subst post2.
      apply bind_run in hr as[[k finalSt][final[hc hr]]];inversion hr;subst kind normal st' out.
      destruct(CachedNestContainerSimulation.cont mode env core ctx
        (K.nestPos(CachedBlockQueries.operations core)(SourceIndex.make env)ctx n)(fun f=>nestPos(ops f)env ctx n)
        core_calls ih(mono n)scopes lookup prog dep kb n0 l(getAppArgs(EConst n0 l))st post k finalSt final
        (CachedIotaLists.args_frame dep(EConst n0 l)hframe)hp hc)as[ho[fc hfc]].
      split;[exact ho|split;[exact hframe|exists(Nat.max fw fc)]];cbn[nestPos].
      rewrite(whnf_run fw(Nat.max fw fc)ltac:(lia)dep e(EConst n0 l)hfw);cbn[bind ret];rewrite hocc;cbn[getAppFn].
      rewrite hg;cbn[bind ret].
      rewrite(BlockPositivityRefinement.cont(ops fc)(ops(Nat.max fw fc))(ops_mono fc(Nat.max fw fc)ltac:(lia))ctx env
        (nestPos(ops fc)env ctx n)(nestPos(ops(Nat.max fw fc))env ctx n)(mono n fc(Nat.max fw fc)ltac:(lia))
        prog kb n0 l(getAppArgs(EConst n0 l))st(k,finalSt)hfc);reflexivity.
    + destruct(getAppFn w1)eqn:hhead;try discriminate.
      * apply bind_run in hr as[h[post2[hh hr]]];apply lift_run in hh as[hh hp2];subst post2.
        apply bind_run in hr as[[][post2[hg hr]]];apply lift_run in hg as[hg hp2];subst post2;inversion hr;subst kind normal st' out.
        split;[exact hp|split;[exact hframe|exists fw]];cbn[nestPos];rewrite(whnf_run fw fw ltac:(lia)dep e(EApp w1 w2)hfw);cbn[bind ret].
        rewrite hocc;cbn[getAppFn];rewrite hhead,hh;cbn[bind ret];rewrite hg;reflexivity.
      * apply bind_run in hr as[[][post2[hg hr]]];apply lift_run in hg as[hg hp2];subst post2.
        apply bind_run in hr as[[k finalSt][final[hc hr]]];inversion hr;subst kind normal st' out.
        destruct(CachedNestContainerSimulation.cont mode env core ctx
          (K.nestPos(CachedBlockQueries.operations core)(SourceIndex.make env)ctx n)(fun f=>nestPos(ops f)env ctx n)
          core_calls ih(mono n)scopes lookup prog dep kb n0 l(getAppArgs(EApp w1 w2))st post k finalSt final
          (CachedIotaLists.args_frame dep(EApp w1 w2)hframe)hp hc)as[ho[fc hfc]].
        split;[exact ho|split;[exact hframe|exists(Nat.max fw fc)]];cbn[nestPos].
        rewrite(whnf_run fw(Nat.max fw fc)ltac:(lia)dep e(EApp w1 w2)hfw);cbn[bind ret];rewrite hocc;cbn[getAppFn];rewrite hhead.
        rewrite hg;cbn[bind ret].
        rewrite(BlockPositivityRefinement.cont(ops fc)(ops(Nat.max fw fc))(ops_mono fc(Nat.max fw fc)ltac:(lia))ctx env
          (nestPos(ops fc)env ctx n)(nestPos(ops(Nat.max fw fc))env ctx n)(mono n fc(Nat.max fw fc)ltac:(lia))
          prog kb n0 l(getAppArgs(EApp w1 w2))st(k,finalSt)hfc);reflexivity.
    + apply SourceReduction.frame_pi in hframe as[ha[hb[hbound hleaves]]].
      apply bind_run in hr as[[][post2[hg hr]]];apply lift_run in hg as[hg hp2];subst post2.
      apply bind_run in hr as[[k[norm finalSt]][final[hrec hr]]];inversion hr;subst kind normal st' out.
      destruct(ih prog(S dep)(S kb)(instantiate1 w2(EFVar dep w1)0)st post k norm finalSt final hp
        (frame_open dep w1 w2 ha hb hbound hleaves)hrec)as[ho[hfn[fr hfr]]].
      split;[exact ho|split;[apply frame_inferred_pi;assumption|exists(Nat.max fw fr)]];cbn[nestPos].
      rewrite(whnf_run fw(Nat.max fw fr)ltac:(lia)dep e(EForall w1 w2)hfw);cbn[bind ret];rewrite hocc,hg;cbn[bind ret].
      rewrite(mono n fr(Nat.max fw fr)ltac:(lia)prog(S dep)(S kb)(instantiate1 w2(EFVar dep w1)0)st(k,(norm,finalSt))hfr);reflexivity.
Qed.
End Simulation.
End CachedNestPosSimulation.
Print Assumptions CachedNestPosSimulation.walk.
