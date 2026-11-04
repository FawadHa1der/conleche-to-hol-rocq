(** The class-declared constructor type resolves before constructor
    installation. Its original declaration was checked there and its
    canonical parameter arguments are the actual block openers. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping
  BlockHoleFacts ConstructorParameterFit ConstructorFieldDomains ClassOwnMetadata
  RestoredTelescopeReading GeneratedMinorResolution.
Import ListNotations.
Unset Implicit Arguments.
Module MinorDeclarationSupport.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping GeneratedMinorResolution.
Lemma original_resolves:forall e env,constsResolve env e=true->Resolves env e.
Proof.
  induction e;intros env he;unfold Resolves,readAt in *;cbn[closeN constsResolve]in *;try exact he;try reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(close_same e2 env 0 1);unfold readAt;rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h1 h2];rewrite(close_same e2 env 0 1);unfold readAt;rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[h12 h3];apply andb_true_iff in h12 as[h1 h2];rewrite(close_same e3 env 0 1);unfold readAt;rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply andb_true_iff in he as[hn he];rewrite hn,IHe by assumption;reflexivity.
Qed.
Lemma specialized_resolves:forall args e declared,instPisWith args e=Some declared->forall env,
  Forall(Resolves env)args->Resolves env e->Resolves env declared.
Proof.
  induction args;intros e declared hr env ha he;cbn[instPisWith]in hr;[inversion hr;subst;exact he|].
  destruct e;try discriminate;apply resolves_pi in he as[hdom hbody];inversion ha;subst.
  apply(IHargs _ _ hr env);[assumption|apply instantiate_resolves;assumption].
Qed.
Theorem block_parameters:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->forall env,
  Forall(Resolves env)(ctxParams ctx).
Proof.
  intros p cvs find ctx holes hb env;unfold blockNestCtx in hb.
  apply bind_ok in hb as[cv[hcv hb]];apply bind_ok in hb as[[ps tail][ho hb]];apply bind_ok in hb as[hs[hh hb]].
  inversion hb;subst ctx;cbn[ctxParams];apply unwrap_ok in ho.
  apply openers_resolve with 0;eapply RestoredTelescopeReading.openPisAtFvars_openers;exact ho.
Qed.
Theorem own_arguments:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->forall ctors ms cls member,
  Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms->majorMember(nth cls ms defaultMajor)=Some member->
  majorArgs(nth cls ms defaultMajor)=ctxParams ctx.
Proof.
  intros p cvs find ctx holes hb ctors ms cls member hown hm.
  assert(hc:cls<length ms).
  { destruct(Nat.lt_ge_cases cls(length ms));[assumption|rewrite nth_overflow in hm by assumption;discriminate]. }
  rewrite Forall_forall in hown;specialize(hown _ (nth_In ms defaultMajor hc)member hm).
  destruct hown as[_[_[ha _]]];rewrite ha.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hb)as[_[_[hn[hl _]]]].
  rewrite <-hn,<-hl;apply firstn_all.
Qed.
Theorem declared_resolves:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  forall ops env0 sourceenv name lps np ni sort prop large cv nf former out sorts,
  checkSumCtor ops env0 sourceenv name lps np ni sort prop large cv nf former=ret(out,sorts)->
  forall classenv tys rd ms cls x member ctors,
  classCtorOf ops classenv p tys rd ms cls(cv,nf)=ret x->
  Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms->majorMember(nth cls ms defaultMajor)=Some member->
  Resolves sourceenv(ctorDeclared x).
Proof.
  intros p cvs find ctx holes hb ops env0 sourceenv name lps np ni sort prop large cv nf former out sorts hc
    classenv tys rd ms cls x member ctors hclass hown hm.
  destruct(ConstructorParameterFit.checked_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as[hchecked hparams].
  destruct(checkConstantVal_inv _ _ _ hchecked)as[_[_[_[_[_[_[hresolve _]]]]]]].
  destruct(ConstructorFieldDomains.own_declared _ _ _ _ _ _ _ _ _ _ hclass hm)as[hdecl hcount];cbn[fst]in hdecl.
  apply(specialized_resolves _ _ _ hdecl sourceenv).
  - rewrite(own_arguments _ _ _ _ _ hb ctors ms cls member hown hm);exact(block_parameters _ _ _ _ _ hb sourceenv).
  - apply original_resolves;exact hresolve.
Qed.
End MinorDeclarationSupport.
Print Assumptions MinorDeclarationSupport.declared_resolves.
