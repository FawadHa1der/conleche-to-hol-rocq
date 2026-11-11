(** Exact source annotations of outside-class seeds come only from the
    block's canonical parameter and member variables. Whole-application
    abstraction is followed by a total replacement over its variable range. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  MajorPreparation SourceFrame CrestReading FreeReplacementReading NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module ClassSeedLeaves.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck MajorPreparation
  ConstructorCrestReading FreeVariableReplacementReading NestedPositivity.
Lemma replaced:forall e f n,fvarRange e<=n->(forall i,i<n->exists image,f i=Some image)->
  forall leaf,In leaf(fvarLeaves(replaceFVars f e))->exists i image,f i=Some image /\In leaf(fvarLeaves image).
Proof.
  induction e;intros f bound range total leaf member;cbn[replaceFVars fvarLeaves fvarRange]in *;
    try contradiction.
  - destruct(total n ltac:(lia))as[image found];rewrite found in member;exists n,image;auto.
  - apply in_app_iff in member as[ha|hb];[exact(IHe1 f bound ltac:(lia)total leaf ha)|exact(IHe2 f bound ltac:(lia)total leaf hb)].
  - apply in_app_iff in member as[ha|hb];[exact(IHe1 f bound ltac:(lia)total leaf ha)|exact(IHe2 f bound ltac:(lia)total leaf hb)].
  - apply in_app_iff in member as[ha|hb];[exact(IHe1 f bound ltac:(lia)total leaf ha)|exact(IHe2 f bound ltac:(lia)total leaf hb)].
  - apply in_app_iff in member as[ha|hbc];[|apply in_app_iff in hbc as[hb|hc]];
      [exact(IHe1 f bound ltac:(lia)total leaf ha)|exact(IHe2 f bound ltac:(lia)total leaf hb)|exact(IHe3 f bound ltac:(lia)total leaf hc)].
  - eapply IHe;eassumption.
Qed.
Theorem argument:forall ctx holes x,
  length(ctxParams ctx)=ctxNumParams ctx->length(ctxNames ctx)=length holes->
  nestHoles ctx=Some holes->fvarRange x<=ctxNumParams ctx->
  SeedLeaves ctx(replaceFVars(nestKeyMap(ctxParams ctx)holes)
    (replaceApps(nestCanonSub(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx))0(ctxNumParams ctx)x)).
Proof.
  intros ctx holes x params members holes_run range hs hs_run leaf member;rewrite holes_run in hs_run;inversion hs_run;subst hs.
  assert(bound:fvarRange(replaceApps(nestCanonSub(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx))0(ctxNumParams ctx)x)
    <=length(ctxParams ctx++holes)).
  { apply replaceApps_fvarRange;[|rewrite length_app,params;lia].
    intros c us h found;pose proof(proj2(canonSub_bounds _ _ _ c us h found));rewrite length_app,params;lia. }
  assert(total:forall i,i<length(ctxParams ctx++holes)->exists image,nestKeyMap(ctxParams ctx)holes i=Some image).
  { intros i hi;rewrite keyMap_append;destruct(nth_error(ctxParams ctx++holes)i)as[image|]eqn:found.
    - exists image;reflexivity.
    - apply nth_error_None in found;lia. }
  destruct(replaced _ _ _ bound total leaf member)as[i[image[found belongs]]].
  exists image;split;[rewrite keyMap_append in found;eapply nth_error_In;exact found|exact belongs].
Qed.
Theorem seed:forall ctx holes n us args np,
  length(ctxParams ctx)=ctxNumParams ctx->length(ctxNames ctx)=length holes->nestHoles ctx=Some holes->
  Forall(SourceFrame.Frame(ctxNumParams ctx))args->
  Forall(SeedLeaves ctx)(keyArgs(fst(nestSeedOf ctx holes n us args np))).
Proof.
  intros ctx holes n us args np params members holes_run framed;unfold nestSeedOf;cbn[fst keyArgs].
  apply Forall_map;apply Forall_forall;intros x member;apply argument;try assumption.
  exact(SourceFrame.wscoped_range _ _(proj1(proj1(Forall_forall _ _)framed x member))).
Qed.
Theorem classes:forall ms ctx holes,
  length(ctxParams ctx)=ctxNumParams ctx->length(ctxNames ctx)=length holes->nestHoles ctx=Some holes->
  Forall(fun m=>Forall(SourceFrame.Frame(ctxNumParams ctx))(majorArgs m))ms->
  Forall(fun q=>Forall(SeedLeaves ctx)(keyArgs(fst q)))(classSeeds ctx holes ms).
Proof.
  induction ms as[|m ms ih];intros ctx holes params members holes_run framed;[constructor|].
  inversion framed as[|? ? head tail];subst;unfold classSeeds;cbn[filterMap];destruct(majorMember m).
  - apply ih;assumption.
  - constructor;[apply seed;assumption|apply ih;assumption].
Qed.
End ClassSeedLeaves.
Print Assumptions ClassSeedLeaves.classes.
