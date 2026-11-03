(** Both actual nestCrest replacement stages, composed on their executed
    output. The source canonical frame is constructed by reading the
    actual parameter/hole images. Its whole-application premise is the
    explicit former-application law, not a constructor-model conclusion. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  ReplacementReading FreeReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorCrestReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping
  WholeApplicationReading FreeVariableReplacementReading.
Module B:=InductiveBlocks.
Lemma replaceApps_bvarBound:forall f b n,
  (forall c us h,f c us=Some h->bvarBound h=0)->
  forall e,bvarBound(replaceApps f b n e)<=bvarBound e.
Proof.
  intros f b n hc e;induction e;cbn[replaceApps bvarBound];try lia.
  - destruct(appHole f b n(EConst n0 l))as[h|]eqn:hh;cbn[bvarBound];[|lia].
    destruct(appHole_origin f b n _ _ hh)as[c[us[hp hf]]];rewrite(hc c us h hf);lia.
  - destruct(appHole f b n(EApp e1 e2))as[h|]eqn:hh;cbn[bvarBound];[|lia].
    destruct(appHole_origin f b n _ _ hh)as[c[us[hp hf]]];rewrite(hc c us h hf);lia.
Qed.
Lemma replaceApps_fvarRange:forall f b n d,
  (forall c us h,f c us=Some h->fvarRange h<=d)->
  forall e,fvarRange e<=d->fvarRange(replaceApps f b n e)<=d.
Proof.
  intros f b n d hc e;induction e;intro he;cbn[replaceApps];simpl in he;try assumption;try reflexivity.
  - destruct(appHole f b n(EConst n0 l))as[h|]eqn:hh;[|exact he].
    destruct(appHole_origin f b n _ _ hh)as[c[us[hp hf]]];exact(hc c us h hf).
  - destruct(appHole f b n(EApp e1 e2))as[h|]eqn:hh.
    + destruct(appHole_origin f b n _ _ hh)as[c[us[hp hf]]];exact(hc c us h hf).
    + simpl;specialize(IHe1 ltac:(lia));specialize(IHe2 ltac:(lia));lia.
  - simpl;specialize(IHe1 ltac:(lia));specialize(IHe2 ltac:(lia));lia.
  - simpl;specialize(IHe1 ltac:(lia));specialize(IHe2 ltac:(lia));lia.
  - simpl;specialize(IHe1 ltac:(lia));specialize(IHe2 ltac:(lia));specialize(IHe3 ltac:(lia));lia.
  - apply IHe;exact he.
Qed.
Lemma canonSub_bounds:forall names us n c v h,nestCanonSub names us n c v=Some h ->
  bvarBound h=0 /\ fvarRange h<=n+length names.
Proof.
  intros names us n c v h hh;unfold nestCanonSub in hh.
  destruct(B.levelListEq v us);try discriminate;destruct(B.findNameIdx names c)as[m|]eqn:hm;try discriminate.
  inversion hh;subst h;simpl;split;[reflexivity|].
  apply B.findNameIdx_sound in hm;assert(m<length names)by(apply nth_error_Some;rewrite hm;discriminate);lia.
Qed.
Lemma instPisWith_scoped:forall args e tail d,
  (forall a,In a args->fvarRange a<=d /\ bvarBound a=0)->
  fvarRange e<=d->bvarBound e=0->instPisWith args e=Some tail ->
  fvarRange tail<=d /\ bvarBound tail=0.
Proof.
  induction args as[|a args ih];intros e tail d ha hf hb hr;cbn[instPisWith]in hr.
  - inversion hr;subst;auto.
  - destruct e;try discriminate;apply(ih(instantiate1 e2 a 0)tail d);[intros x hx;apply ha;right;exact hx| | |exact hr].
    + apply fvarRange_instantiate1_bound;[simpl in hf;lia|exact(proj1(ha a(or_introl eq_refl)))].
    + pose proof(bvarBound_instantiate1 e2 a 0(proj2(ha a(or_introl eq_refl)))ltac:(simpl in hb;lia));lia.
Qed.
Lemma nestPhs_scoped:forall n d,n<=d->forall a,In a(nestPhs n)->fvarRange a<=d /\ bvarBound a=0.
Proof.
  intros n d hn a ha;apply in_map_iff in ha as[i[<- hi]];apply in_seq in hi;simpl;split;lia.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem nestCrest_read:forall names us ds holes cty crest dt target,
  length names=length holes ->
  (forall h,In h(ds++holes)->bvarBound h=0)->
  fvarRange cty<=length(ds++holes)->bvarBound cty=0->
  ImageLaw cval env phi(nestCanonSub names us(length ds))0(length ds)(length(ds++holes))
    (imageFrame cval env phi dt target(ds++holes))->
  nestCrest names us ds holes cty=Some crest ->
  exists tail,instPisWith(nestPhs(length ds))cty=Some tail /\
    interp cval env phi target(readAt dt crest)=
    interp cval env phi(imageFrame cval env phi dt target(ds++holes))(readAt(length(ds++holes))tail).
Proof.
  intros names us ds holes cty crest dt target hlen hc hf hb hl hr.
  unfold nestCrest,nestCanonCrest in hr;destruct(instPisWith(nestPhs(length ds))cty)as[tail|]eqn:ht;try discriminate.
  inversion hr;subst crest;exists tail;split;[reflexivity|].
  destruct(instPisWith_scoped(nestPhs(length ds))cty tail(length(ds++holes))
    (nestPhs_scoped(length ds)(length(ds++holes))ltac:(rewrite length_app;lia))hf hb ht)as[htf htb].
  rewrite(keyMap_readAt cval env phi ds holes dt target _ hc).
  - apply replaceApps_readAt;[intros c v h hh;exact(proj1(canonSub_bounds names us(length ds)c v h hh))|exact hl].
  - apply replaceApps_fvarRange;[|exact htf];intros c v h hh;pose proof(proj2(canonSub_bounds names us(length ds)c v h hh));rewrite length_app;lia.
  - pose proof(replaceApps_bvarBound(nestCanonSub names us(length ds))0(length ds)
      (fun c v h hh=>proj1(canonSub_bounds names us(length ds)c v h hh))tail);lia.
Qed.
End Reading.
End ConstructorCrestReading.
Print Assumptions ConstructorCrestReading.nestCrest_read.
