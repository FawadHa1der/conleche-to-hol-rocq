(** Frames of constructor crests for arbitrary nested container groups.
    Parameters and holes may live above the root group; only their actual
    hereditary frames are required, not contiguous root numbering. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts
  SourceFrame SourceReduction CrestReading CrestBindingSyntax FreeReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestCrestFrames.
Import BlockInstallation BlockPositivity SourceFrame MajorPreparation OpenSyntaxFacts ConstructorCrestReading FreeVariableReplacementReading.
Lemma replaced:forall e f d n,fvarRange e<=n->
  (forall i,i<n->exists h,f i=Some h/\Frame d h)->
  WScoped d(replaceFVars f e)/\LeavesBounded(replaceFVars f e).
Proof.
  induction e;intros f d k hr hm;cbn[replaceFVars fvarRange]in *;
    try(solve[split;[reflexivity|intros leaf hl;cbn[fvarLeaves]in hl;contradiction]]).
  - destruct(hm n ltac:(lia))as[h[hh[hf[hb hl]]]];rewrite hh;auto.
  - destruct(IHe1 f d k ltac:(lia)hm)as[ha hla];destruct(IHe2 f d k ltac:(lia)hm)as[hb hlb].
    split;[apply andb_true_iff;auto|intros leaf hl;apply in_app_iff in hl;destruct hl;auto].
  - destruct(IHe1 f d k ltac:(lia)hm)as[ha hla];destruct(IHe2 f d k ltac:(lia)hm)as[hb hlb].
    split;[apply andb_true_iff;auto|intros leaf hl;apply in_app_iff in hl;destruct hl;auto].
  - destruct(IHe1 f d k ltac:(lia)hm)as[ha hla];destruct(IHe2 f d k ltac:(lia)hm)as[hb hlb].
    split;[apply andb_true_iff;auto|intros leaf hl;apply in_app_iff in hl;destruct hl;auto].
  - destruct(IHe1 f d k ltac:(lia)hm)as[ha hla];destruct(IHe2 f d k ltac:(lia)hm)as[hb hlb];destruct(IHe3 f d k ltac:(lia)hm)as[hc hlc].
    split;[unfold WScoped;cbn[wscopedB];repeat rewrite andb_true_iff;repeat split;assumption|intros leaf hl;cbn[fvarLeaves]in hl;repeat rewrite in_app_iff in hl;destruct hl as[hl|[hl|hl]];auto].
  - exact(IHe f d k hr hm).
Qed.
Theorem crest:forall names us ds holes cty crest d,
  length names=length holes->fvarRange cty<=length(ds++holes)->bvarBound cty=0->
  Forall(Frame d)(ds++holes)->nestCrest names us ds holes cty=Some crest->Frame d crest.
Proof.
  intros names us ds holes cty crest d hlen hr hb hf hcrest.
  assert(hbounded:bvarBound crest=0).
  { apply(CrestBindingSyntax.bounded names us ds holes cty crest hr hb);[|exact hcrest].
    intros h hh;exact(proj1(proj2(proj1(Forall_forall _ _)hf h hh))). }
  unfold nestCrest,nestCanonCrest in hcrest.
  destruct(instPisWith(nestPhs(length ds))cty)as[tail|]eqn:ht;try discriminate;inversion hcrest;subst crest.
  destruct(instPisWith_scoped(nestPhs(length ds))cty tail(length(ds++holes))
    (nestPhs_scoped(length ds)(length(ds++holes))ltac:(rewrite length_app;lia))hr hb ht)as[htr htb].
  assert(ha:fvarRange(replaceApps(nestCanonSub names us(length ds))0(length ds)tail)<=length(ds++holes)).
  { apply replaceApps_fvarRange;[|exact htr].
    intros c v h hh;pose proof(proj2(canonSub_bounds names us(length ds)c v h hh));rewrite length_app;lia. }
  destruct(replaced _ (nestKeyMap ds holes)d(length(ds++holes))ha)as[hw hl].
  - intros i hi;rewrite keyMap_append;destruct(nth_error(ds++holes)i)as[h|]eqn:hh.
    + exists h;split;[reflexivity|apply(proj1(Forall_forall _ _)hf);eapply nth_error_In;exact hh].
    + apply nth_error_None in hh;lia.
  - split;[exact hw|split;assumption].
Qed.
Theorem instantiate:forall args e tail d,Forall(Frame d)args->Frame d e->
  instPisWith args e=Some tail->Frame d tail.
Proof.
  intro args;induction args as[|a args ih];intros e tail d hs hf hr;[inversion hr;subst;exact hf|].
  inversion hs as[|x xs ha ht];subst;destruct e;cbn[instPisWith]in hr;try discriminate.
  apply SourceReduction.frame_pi in hf as[hdom[hw[hb hl]]].
  apply(ih (instantiate1 e2 a 0) tail d ht);[apply frame_instantiate;assumption|exact hr].
Qed.
End NestCrestFrames.
Print Assumptions NestCrestFrames.crest.
Print Assumptions NestCrestFrames.instantiate.
