(** Outside-class seed arguments use the exact source whole-application
    abstraction and canonical variable replacement. Both preserve the
    root frame obtained from the actual block context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceFrame CrestReading CrestBindingSyntax FreeReplacementReading NestCrestFrames.
Import ListNotations.
Unset Implicit Arguments.
Module ClassSeedFrames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  ConstructorCrestReading FreeVariableReplacementReading.
Theorem argument:forall ctx holes d x,
  length(ctxParams ctx)=ctxNumParams ctx->length(ctxNames ctx)=length holes->
  Forall(Frame d)(ctxParams ctx++holes)->Frame(ctxNumParams ctx)x->
  Frame d(replaceFVars(nestKeyMap(ctxParams ctx)holes)
    (replaceApps(nestCanonSub(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx))0(ctxNumParams ctx)x)).
Proof.
  intros ctx holes d x hparams hholes himages[hscope[hbound hleaves]].
  pose proof(wscoped_range x(ctxNumParams ctx)hscope)as hrange.
  set(f:=nestCanonSub(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx)).
  assert(hr:fvarRange(replaceApps f 0(ctxNumParams ctx)x)<=length(ctxParams ctx++holes)).
  { apply replaceApps_fvarRange.
    - intros c us h hh;pose proof(proj2(canonSub_bounds _ _ _ c us h hh));rewrite length_app,hparams;lia.
    - rewrite length_app,hparams;lia. }
  assert(himages':forall i,i<length(ctxParams ctx++holes)->exists h,
    nestKeyMap(ctxParams ctx)holes i=Some h/\Frame d h).
  { intros i hi;rewrite keyMap_append;destruct(nth_error(ctxParams ctx++holes)i)as[h|]eqn:hh.
    - exists h;split;[reflexivity|apply(proj1(Forall_forall _ _)himages);eapply nth_error_In;exact hh].
    - apply nth_error_None in hh;lia. }
  destruct(NestCrestFrames.replaced _ _ d _ hr himages')as[hw hl];split;[exact hw|split;[|exact hl]].
  pose proof(replaceApps_bvarBound f 0(ctxNumParams ctx)
    (fun c us h hh=>proj1(canonSub_bounds _ _ _ c us h hh))x)as hb.
  pose proof(CrestBindingSyntax.replace_bounded(replaceApps f 0(ctxNumParams ctx)x)(nestKeyMap(ctxParams ctx)holes)
    ltac:(intros i h hh;rewrite keyMap_append in hh;exact(proj1(proj2(proj1(Forall_forall _ _)himages h(nth_error_In _ _ hh))))))as hb'.
  lia.
Qed.
Theorem seed:forall ctx holes d i us args np,
  length(ctxParams ctx)=ctxNumParams ctx->length(ctxNames ctx)=length holes->
  Forall(Frame d)(ctxParams ctx++holes)->Forall(Frame(ctxNumParams ctx))args->
  Forall(Frame d)(keyArgs(fst(nestSeedOf ctx holes i us args np))).
Proof.
  intros ctx holes d i us args np hp hh hi ha;unfold nestSeedOf;cbn[fst keyArgs];apply Forall_map.
  eapply Forall_impl;[|exact ha];intros x hx;apply argument;assumption.
Qed.
Theorem classes:forall ms ctx holes d,
  length(ctxParams ctx)=ctxNumParams ctx->length(ctxNames ctx)=length holes->
  Forall(Frame d)(ctxParams ctx++holes)->Forall(fun m=>Forall(Frame(ctxNumParams ctx))(majorArgs m))ms->
  Forall(fun q=>Forall(Frame d)(keyArgs(fst q)))(classSeeds ctx holes ms).
Proof.
  intro ms;induction ms as[|m ms ih];intros ctx holes d hp hh hi ha;[constructor|].
  inversion ha as[|a rest hm hrest];subst;unfold classSeeds;cbn[filterMap];destruct(majorMember m).
  - apply ih;assumption.
  - constructor;[apply seed;assumption|apply ih;assumption].
Qed.
End ClassSeedFrames.
Print Assumptions ClassSeedFrames.classes.
