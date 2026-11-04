(** Exact source bindings for both stages of the actual constructor
    crest transformation. Canonical placeholders are replaced by the real
    parameter and member-hole expressions before frames are established. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts
  MajorPreparation SourceFrame FreeReplacementReading CrestReading
  SourceVariableBindings SourceOpenBindings.
Import ListNotations.
Unset Implicit Arguments.
Module CrestBindingSyntax.
Import BlockInstallation BlockPositivity OpenSyntaxFacts MajorPreparation SourceFrame
  SourceVariableBindings SourceOpenBindings ConstructorCrestReading FreeVariableReplacementReading.
Lemma replace_bounded:forall e f,
  (forall i h,f i=Some h->bvarBound h=0)->bvarBound(replaceFVars f e)<=bvarBound e.
Proof.
  induction e;intros f hc;cbn[replaceFVars bvarBound];try lia.
  - destruct(f n)as[h|]eqn:hh;[rewrite(hc n h hh)|];reflexivity.
  - specialize(IHe1 f hc);specialize(IHe2 f hc);lia.
  - specialize(IHe1 f hc);specialize(IHe2 f hc);lia.
  - specialize(IHe1 f hc);specialize(IHe2 f hc);lia.
  - specialize(IHe1 f hc);specialize(IHe2 f hc);specialize(IHe3 f hc);lia.
  - exact(IHe f hc).
Qed.
Theorem known:forall names us ds holes cty crest vars,
  length names=length holes->fvarRange cty<=length(ds++holes)->bvarBound cty=0->
  (forall h,In h(ds++holes)->Known vars h)->
  nestCrest names us ds holes cty=Some crest->Known vars crest.
Proof.
  intros names us ds holes cty crest vars hl hf hb hi hr.
  unfold nestCrest,nestCanonCrest in hr;destruct(instPisWith(nestPhs(length ds))cty)as[tail|]eqn:ht;try discriminate;
    inversion hr;subst crest.
  destruct(instPisWith_scoped(nestPhs(length ds))cty tail(length(ds++holes))
    (nestPhs_scoped(length ds)(length(ds++holes))ltac:(rewrite length_app;lia))hf hb ht)as[htf htb].
  apply(known_images _ (length(ds++holes))).
  - intros i hb';rewrite keyMap_append;destruct(nth_error(ds++holes)i)as[h|]eqn:hh.
    + exists h;split;[reflexivity|apply hi;eapply nth_error_In;exact hh].
    + apply nth_error_None in hh;lia.
  - apply replaceApps_fvarRange;[|exact htf].
    intros c v h hh;pose proof(proj2(canonSub_bounds names us(length ds)c v h hh));rewrite length_app;lia.
Qed.
Theorem bounded:forall names us ds holes cty crest,
  fvarRange cty<=length(ds++holes)->bvarBound cty=0->
  (forall h,In h(ds++holes)->bvarBound h=0)->
  nestCrest names us ds holes cty=Some crest->bvarBound crest=0.
Proof.
  intros names us ds holes cty crest hf hb hc hr.
  unfold nestCrest,nestCanonCrest in hr;destruct(instPisWith(nestPhs(length ds))cty)as[tail|]eqn:ht;try discriminate;
    inversion hr;subst crest.
  destruct(instPisWith_scoped(nestPhs(length ds))cty tail(length(ds++holes))
    (nestPhs_scoped(length ds)(length(ds++holes))ltac:(rewrite length_app;lia))hf hb ht)as[htf htb].
  pose proof(replaceApps_bvarBound(nestCanonSub names us(length ds))0(length ds)
    (fun c v h hh=>proj1(canonSub_bounds names us(length ds)c v h hh))tail)as ha.
  pose proof(replace_bounded (replaceApps(nestCanonSub names us(length ds))0(length ds)tail)(nestKeyMap ds holes)
    ltac:(intros i h hh;apply hc;eapply nth_error_In;rewrite <-keyMap_append;exact hh));lia.
Qed.
Theorem frame:forall names us ds holes cty crest,
  length names=length holes->fvarRange cty<=length(ds++holes)->bvarBound cty=0->
  Bound(ds++holes)->nestCrest names us ds holes cty=Some crest->Frame(length(ds++holes))crest.
Proof.
  intros names us ds holes cty crest hl hf hb hvars hr.
  apply known_frame.
  - intros i ty hh;destruct(hvars i(EFVar i ty)hh)as[t[he[ht hk]]];inversion he;subst;exact ht.
  - exact(known names us ds holes cty crest _ hl hf hb (self _ hvars)hr).
  - apply(bounded names us ds holes cty crest hf hb);[|exact hr].
    intros h hh;apply In_nth_error in hh as[i hh];destruct(hvars i h hh)as[ty[-> _]];reflexivity.
Qed.
End CrestBindingSyntax.
Print Assumptions CrestBindingSyntax.frame.
