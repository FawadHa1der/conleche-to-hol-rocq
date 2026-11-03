(** Discharge the whole-application replacement law from applications of
    the installed former values to the actual parameter values. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity OpenTyping ReplacementReading FreeReplacementReading CrestReading.
Import ListNotations.
Unset Implicit Arguments.
Module FormerReplacementReading.
Import BlockInstallation BlockPositivity OpenTyping WholeApplicationReading FreeVariableReplacementReading.
Module B:=InductiveBlocks.
Lemma levelListEq_sound:forall xs ys,B.levelListEq xs ys=true->xs=ys.
Proof.
  induction xs;intros[|y ys]he;simpl in he;try discriminate;[reflexivity|].
  apply andb_true_iff in he as[ha hs];apply Level_eqb_eq in ha;subst y;f_equal;apply IHxs;exact hs.
Qed.
Lemma map_seq_nth:forall(A:Type)(xs:list A)default,map(fun i=>nth i xs default)(seq 0(length xs))=xs.
Proof.
  intros A xs;induction xs as[|x xs ih];intro d;[reflexivity|].
  cbn[length seq map nth];rewrite <-(seq_shift(length xs)0),map_map;cbn[nth];rewrite ih;reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma placeholderValues_seq:forall n d b(base:nat->V),
  placeholderValues d b n base=map(fun i=>base(d-1-i))(seq b n).
Proof.
  induction n;intros d b base;[reflexivity|].
  cbn[placeholderValues];rewrite IHn,seq_S,map_app;reflexivity.
Qed.
Lemma placeholderValues_images:forall ds holes dt target,
  placeholderValues(length(ds++holes))0(length ds)(imageFrame cval env phi dt target(ds++holes))=
  map(fun e=>interp cval env phi target(readAt dt e))ds.
Proof.
  intros ds holes dt target;rewrite placeholderValues_seq.
  rewrite <-(map_seq_nth Expr ds(ESort LZero))at 2;rewrite map_map;apply map_ext_in;intros i hi.
  apply in_seq in hi;unfold imageFrame.
  replace(length(ds++holes)-1-(length(ds++holes)-1-i))with i by(rewrite length_app;lia).
  rewrite app_nth1 by lia;reflexivity.
Qed.
Definition FormerApplications names us ds holes dt target:=forall m c h,
  nth_error names m=Some c->nth_error holes m=Some h->
  SpineModel.apps(interp cval env phi target(EConst c us))
    (map(fun e=>interp cval env phi target(readAt dt e))ds)=interp cval env phi target(readAt dt h).
Theorem formerApplications_imageLaw:forall names us ds holes dt target,
  length names=length holes->FormerApplications names us ds holes dt target->
  ImageLaw cval env phi(nestCanonSub names us(length ds))0(length ds)(length(ds++holes))
    (imageFrame cval env phi dt target(ds++holes)).
Proof.
  intros names us ds holes dt target hlen hl c v h hh;unfold nestCanonSub in hh.
  destruct(B.levelListEq v us)eqn:hv;try discriminate;apply levelListEq_sound in hv;subst v.
  destruct(B.findNameIdx names c)as[m|]eqn:hm;try discriminate;inversion hh;subst h.
  apply B.findNameIdx_sound in hm;assert(hm':m<length holes)by(rewrite <-hlen;apply nth_error_Some;rewrite hm;discriminate).
  rewrite placeholderValues_images;cbn[readAt closeN interp].
  unfold imageFrame;cbn[Nat.add];replace(length(ds++holes)-1-(length(ds++holes)-1-(length ds+m)))with(length ds+m)by(rewrite length_app;lia).
  rewrite app_nth2 by lia;replace(length ds+m-length ds)with m by lia.
  apply(hl m c(nth m holes(ESort LZero)));[exact hm|apply nth_error_nth';exact hm'].
Qed.
Theorem nestCrest_former_read:forall names us ds holes cty crest dt target,
  length names=length holes->FormerApplications names us ds holes dt target->
  (forall h,In h(ds++holes)->bvarBound h=0)->
  fvarRange cty<=length(ds++holes)->bvarBound cty=0->
  nestCrest names us ds holes cty=Some crest ->
  exists tail,instPisWith(nestPhs(length ds))cty=Some tail /\
    interp cval env phi target(readAt dt crest)=
    interp cval env phi(imageFrame cval env phi dt target(ds++holes))(readAt(length(ds++holes))tail).
Proof.
  intros names us ds holes cty crest dt target hlen hl hc hf hb hr.
  eapply ConstructorCrestReading.nestCrest_read;eauto;apply formerApplications_imageLaw;assumption.
Qed.
End Reading.
End FormerReplacementReading.
Print Assumptions FormerReplacementReading.nestCrest_former_read.
