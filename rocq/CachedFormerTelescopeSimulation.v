(** Actual shared-cache former normalization yields one finite pure
    telescope run. Every intermediate query frame is derived from the
    previous successful query, including the freshly opened Pi binder. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceReduction CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks
  CachedBlockInstall CachedBlockQueries BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFormerTelescopeSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma monotone:forall mode f g,f<=g->forall env n i e,
  Refines(whnfTelescope(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env i n e)
    (whnfTelescope(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env i n e).
Proof. intros;apply BlockStageRefinement.telescope,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem telescope:forall n s i e ds u out,CSOK mode env s->Frame i e->
  K.whnfTelescope(CachedBlockQueries.operations r)(SourceIndex.make env)i n e s=ret((ds,u),out)->
  CSOK mode env out /\exists fuel,whnfTelescope(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env i n e=ret(ds,u).
Proof.
  intro n;induction n as[|n ih];intros s i e ds u out hs he hr;cbn[K.whnfTelescope]in hr.
  - apply bind_run in hr as[w[post[hw hr]]].
    destruct(CachedFramedCalls.normal mode env r calls s i e hs he w post hw)as[hp[hframe[f hf]]].
    destruct w;try discriminate;inversion hr;subst ds u out.
    split;[exact hp|exists f];cbn[whnfTelescope CoreReduction.checkerOps opWhnf].
    change(CoreReduction.whnf(CoreKnot.pureKnot mode f)env i e=ret(ESort l))in hf;rewrite hf;reflexivity.
  - apply bind_run in hr as[w[post[hw hr]]].
    destruct(CachedFramedCalls.normal mode env r calls s i e hs he w post hw)as[hp[hframe[f hf]]].
    destruct w as[b|b ty|l|name us|a b|a b|dom body|ty v b|lit|name idx e'];try discriminate.
    apply bind_run in hr as[[rest level][final[ht hr]]];inversion hr;subst ds u out.
    apply SourceReduction.frame_pi in hframe as[hd[hb[hn hl]]].
    destruct(ih post(S i)(instantiate1 body(EFVar i dom)0)rest level final hp(frame_open i dom body hd hb hn hl)ht)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[whnfTelescope CoreReduction.checkerOps opWhnf].
    change(CoreReduction.whnf(CoreKnot.pureKnot mode f)env i e=ret(EForall dom body))in hf.
    rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots f(Nat.max f g)(Nat.le_max_l f g)mode)env i e(EForall dom body)hf).
    cbn[bind ret];rewrite(monotone mode g(Nat.max f g)(Nat.le_max_r f g)env n(S i)(instantiate1 body(EFVar i dom)0)(rest,level)hg);reflexivity.
Qed.
End Simulation.
End CachedFormerTelescopeSimulation.
Print Assumptions CachedFormerTelescopeSimulation.telescope.
