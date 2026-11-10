(** Actual cached constructor normalization inside root or nested groups.
    Scoped stored signatures and framed substitution images derive every
    core query frame; normalized constructor telescopes retain frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatConstructorInstall SourceIndex
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame CachedStoredFrames
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedBinderSimulation CachedDeclarationChecks
  CachedBlockQueries CachedBlockPositivity NestCrestFrames NestStoredConstructors
  BlockPositivityRefinement CachedNestFieldsSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNestConstructorsSimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI)(ctx:NestCtx)
  (r:Expr->K.Walk)(p:nat->Expr->Walk).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Hypothesis calls:forall e,CachedNestFieldsSimulation.Walks mode env(r e)(fun f=>p f e).
Hypothesis mono:forall f g,f<=g->forall e,BlockPositivityRefinement.Walks(p f e)(p g e).
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ctors_mono:forall f g,f<=g->forall prog hi us ds names holes cs st,
  Refines(nestCtors ctx(ops f)env(p f)prog hi us ds names holes cs st)
    (nestCtors ctx(ops g)env(p g)prog hi us ds names holes cs st).
Proof.
  intros;apply BlockPositivityRefinement.ctors;[apply checker_refines,CoreFuelMonotonicity.all_slots;assumption|intro;apply mono;assumption].
Qed.
Theorem constructors:forall cs prog hi us ds names holes st s os finalSt out,
  Forall(fun c=>NestStoredConstructors.Closed(fst c))cs->
  length names=length holes->Forall(Frame hi)(ds++holes)->CSOK mode env s->
  K.nestCtors ctx(CachedBlockQueries.operations core)(SourceIndex.make env)r prog hi us ds names holes cs st s=ret((os,finalSt),out)->
  CSOK mode env out/\Forall(fun o=>Frame hi(snd o))os/\exists fuel,
  nestCtors ctx(ops fuel)env(p fuel)prog hi us ds names holes cs st=ret(os,finalSt).
Proof.
  intro cs;induction cs as[|[cv nf]cs ih];intros prog hi us ds names holes st s os finalSt out hcs hlen himages hs hr;cbn[K.nestCtors]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - inversion hcs as[|c cs' hcv hrest];subst;cbn[fst]in hcv;destruct hcv as[hfree hbound].
    apply bind_run in hr as[[][s0[hdup hr]]];apply lift_run in hdup as[hdup he];subst s0.
    apply bind_run in hr as[crest[s0[hcrest hr]]];apply lift_run in hcrest as[hcrest he];subst s0;apply unwrap_ok in hcrest.
    assert(hframe:Frame hi crest).
    { eapply NestCrestFrames.crest;[exact hlen| | |exact himages|exact hcrest].
      - rewrite(FlatConstructorInstallation.hasFvar_range _ ltac:(rewrite CachedStoredFrames.levels_fvar;exact hfree));lia.
      - rewrite CachedStoredFrames.levels_bound;exact hbound. }
    apply bind_run in hr as[ty[post[hinf hr]]];apply bind_run in hr as[u[post2[hsort hr]]].
    apply bind_run in hr as[[ks[nds[cur nextSt]]][post3[hfields hr]]].
    apply bind_run in hr as[[][post4[hdep hr]]];apply lift_run in hdep as[hdep he];subst post4.
    apply bind_run in hr as[[][post4[hret hr]]];apply lift_run in hret as[hret he];subst post4.
    apply bind_run in hr as[[restOs restSt][final[hrec hr]]];inversion hr;subst os finalSt out.
    destruct(CachedFramedCalls.inference mode env core core_calls s hi crest hs hframe ty post hinf)as[hp[hty[fi hfi]]].
    destruct(CachedBinderSimulation.sort mode env core core_calls post hi ty u post2 hp hty hsort)as[hp2[fs hfs]].
    cbn[fst snd]in hfields,hrec,hdep,hret.
    destruct(CachedNestFieldsSimulation.fields mode env(r crest)(fun f=>p f crest)(calls crest)
      (fun f g h=>mono f g h crest)nf prog hi 0 crest st post2 ks nds cur nextSt post3 hp2
      ltac:(rewrite Nat.add_0_r;exact hframe)hfields)
      as[hp3[hds[hn[hk[hcur[fw hfw]]]]]].
    destruct(ih prog hi us ds names holes _ post3 restOs restSt final hrest hlen himages hp3 hrec)
      as[ho[hrestFrames[fr hfr]]].
    split;[exact ho|split].
    + constructor;[cbn[snd];apply CachedNestFieldsSimulation.close;[rewrite Nat.add_0_r in hds;exact hds|rewrite hn;rewrite Nat.add_0_r in hcur;exact hcur]|exact hrestFrames].
    + exists(Nat.max fi(Nat.max fs(Nat.max fw fr)));cbn[nestCtors].
      rewrite hdup;cbn[bind ret];rewrite hcrest;cbn[unwrap bind ret].
      unfold ops;cbn[CoreReduction.checkerOps opInfer opEnsureSort].
      change(CoreReduction.infer(CoreKnot.pureKnot mode fi)env hi crest=ret ty)in hfi.
      rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi (Nat.max fi(Nat.max fs(Nat.max fw fr))) ltac:(lia)mode)env hi crest ty hfi);cbn[bind ret].
      unfold CoreReduction.ensureSort.
      rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fs (Nat.max fi(Nat.max fs(Nat.max fw fr))) ltac:(lia)mode)env hi ty(ESort u)hfs);cbn[bind ret].
      rewrite(BlockPositivityRefinement.fields(p fw crest)(p(Nat.max fi(Nat.max fs(Nat.max fw fr)))crest)
        (mono fw (Nat.max fi(Nat.max fs(Nat.max fw fr))) ltac:(lia)crest)prog hi nf 0 crest st(ks,(nds,(cur,nextSt)))hfw);cbn[bind ret fst snd].
      rewrite hdep;cbn[bind ret];rewrite hret;cbn[bind ret].
      pose proof(ctors_mono fr (Nat.max fi(Nat.max fs(Nat.max fw fr))) ltac:(lia)prog hi us ds names holes cs _ (restOs,restSt)hfr)as htail.
      unfold ops in htail;cbn[CoreReduction.checkerOps]in htail;rewrite htail;reflexivity.
Qed.
End Simulation.
End CachedNestConstructorsSimulation.
Print Assumptions CachedNestConstructorsSimulation.constructors.
