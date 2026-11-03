(** The recursive-field image map is evaluated after all constructor
    arguments, although it only substitutes fields preceding that field.
    This derives the required frame law by stepping through the prefix
    and then extending only the target frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  FlatPosMono HoleMono CtorReturn ParameterReading FlatFieldTelescope FreeReplacementReading
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths.
Import ListNotations.
Unset Implicit Arguments.
Module RecursiveImageFrames.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading.
Lemma safe_weaken:forall ds dt f,SafeImages ds dt f->forall n,SafeImages ds(dt+n)f.
Proof. intros ds dt f[he hn]n;split;[intros i e hi hf;destruct(he i e hi hf);split;[lia|assumption]|intros i hi hf;specialize(hn i hi hf);lia]. Qed.
Lemma openers_firstn:forall xs dt,Openers dt xs->forall n,Openers dt(firstn n xs).
Proof. induction xs as[|x xs ih];intros dt hx[|n];cbn[firstn Openers];try exact I;destruct hx as[hh ht];split;[exact hh|apply ih;exact ht]. Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem image_law_weaken:forall f ds dt source target,
  SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->forall xs,
  FreeVariableReplacementReading.FreeImageLaw cval env phi f ds(dt+length xs)source(HoleMonotonicity.consList xs target).
Proof.
  intros f ds dt source target[hs hn]hl xs i hi;specialize(hl i hi);destruct(f i)as[e|]eqn:he.
  - destruct(hs i e hi he)as[hf hb];unfold readAt;rewrite closeN_add by lia;rewrite interp_liftN.
    transitivity(interp cval env phi target(closeN dt 0 e));[apply interp_ext;apply ParameterTelescopeReading.shiftE_consList|exact hl].
  - assert(hit:i<dt)by(exact(hn i hi he)).
    rewrite ConstructorReturnReading.consList_high by lia;replace(dt+length xs-1-i-length xs)with(dt-1-i)by lia;exact hl.
Qed.
Theorem imagesAfter_laws:forall vs ds dt f source target,
  Openers dt vs->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  forall xs,length xs=length vs->
  SafeImages(ds+length vs)(dt+length vs)(imagesAfter f ds vs) /\
  FreeVariableReplacementReading.FreeImageLaw cval env phi(imagesAfter f ds vs)(ds+length vs)(dt+length vs)
    (HoleMonotonicity.consList xs source)(HoleMonotonicity.consList xs target).
Proof.
  induction vs as[|v vs ih];intros ds dt f source target hv hs hl xs hx;destruct xs as[|x xs];try discriminate.
  - rewrite !Nat.add_0_r;split;assumption.
  - destruct hv as[[ty ->]hv];cbn[imagesAfter HoleMonotonicity.consList length].
    replace(ds+S(length vs))with(S ds+length vs)by lia;replace(dt+S(length vs))with(S dt+length vs)by lia.
    apply ih;[exact hv|apply update_safe;exact hs|apply image_law_step;assumption|simpl in hx;lia].
Qed.
Theorem prefix_law:forall vs ds dt f source target,
  Openers dt vs->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  forall xs j,length xs=length vs->j<=length vs->
  SafeImages(ds+j)(dt+length xs)(imagesAfter f ds(firstn j vs)) /\
  FreeVariableReplacementReading.FreeImageLaw cval env phi(imagesAfter f ds(firstn j vs))(ds+j)(dt+length xs)
    (HoleMonotonicity.consList(firstn j xs)source)(HoleMonotonicity.consList xs target).
Proof.
  intros vs ds dt f source target hv hs hl xs j hx hj.
  assert(hvl:length(firstn j vs)=j)by(rewrite length_firstn;apply Nat.min_l;exact hj).
  assert(hxl:length(firstn j xs)=j)by(rewrite length_firstn;apply Nat.min_l;lia).
  destruct(imagesAfter_laws(firstn j vs)ds dt f source target(openers_firstn vs dt hv j)hs hl(firstn j xs)ltac:(lia))as[hs' hl'].
  rewrite hvl in hs',hl'.
  pose proof(safe_weaken _ _ _ hs'(length(skipn j xs)))as hs''.
  pose proof(image_law_weaken _ _ _ _ _ hs' hl'(skipn j xs))as hl''.
  rewrite length_skipn in hs'',hl'';replace(dt+j+(length xs-j))with(dt+length xs)in hs'',hl'' by lia.
  rewrite FlatFieldTelescope.consList_append,firstn_skipn in hl'';auto.
Qed.
End Reading.
End RecursiveImageFrames.
Print Assumptions RecursiveImageFrames.prefix_law.
