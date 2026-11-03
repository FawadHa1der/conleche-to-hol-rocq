(** Semantic fidelity of the source whole-application replacement.
    Free variables are read through closeN throughout; the legacy EFVar=pt
    branch of interp is never used. Matching applications and images are
    bound-variable closed, so their reading is stable under any binders. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping.
Import ListNotations.
Unset Implicit Arguments.
Module WholeApplicationReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Lemma phApp_closed : forall n e b c us,phApp b e n=Some(c,us)->bvarBound e=0.
Proof.
  induction n;intros e b c us hr;destruct e;cbn[phApp]in hr;try discriminate.
  - reflexivity.
  - destruct e2;discriminate.
  - destruct e2;try discriminate;destruct(n0 =? b+n)eqn:he;try discriminate;simpl.
    rewrite(IHn e1 b c us hr);reflexivity.
Qed.
Lemma appHole_origin : forall f b n e h,appHole f b n e=Some h ->
  exists c us,phApp b e n=Some(c,us)/\f c us=Some h.
Proof.
  intros f b n e h hr;unfold appHole,optionBind in hr;destruct(phApp b e n)as[[c us]|]eqn:hp;try discriminate;exists c,us;auto.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition ShiftFrame k(rho base:nat->V):=forall i,rho(k+i)=base i.
Lemma shiftFrame_zero:forall rho,ShiftFrame 0 rho rho.
Proof. intros rho i;reflexivity. Qed.
Lemma shiftFrame_push:forall k rho base,ShiftFrame k rho base->forall x,ShiftFrame(S k)(push x rho)base.
Proof. intros k rho base hr x i;cbn[push Nat.add];exact(hr i). Qed.
Lemma interp_closeN_shift:forall e d,bvarBound e=0->forall k rho base,ShiftFrame k rho base ->
  interp cval env phi rho(closeN d k e)=interp cval env phi base(readAt d e).
Proof.
  intros e d hb k rho base hr.
  pose proof(closeN_shift_cursor e d k 0 ltac:(lia))as he;cbn[Nat.add]in he;rewrite he,interp_liftN;apply interp_ext;intro i.
  unfold shiftE;simpl;replace(i+k)with(k+i)by lia;apply hr.
Qed.
Fixpoint placeholderValues d b n(base:nat->V):list V:=match n with
  |0=>[]|S n=>placeholderValues d b n base++[base(d-1-(b+n))]end.
Lemma phApp_read:forall n e b c us,phApp b e n=Some(c,us)->forall d base,
  interp cval env phi base(readAt d e)=
  SpineModel.apps(interp cval env phi base(EConst c us))(placeholderValues d b n base).
Proof.
  induction n;intros e b c us hr d base;destruct e;cbn[phApp]in hr;try discriminate.
  - inversion hr;reflexivity.
  - destruct e2;discriminate.
  - destruct e2;try discriminate;destruct(n0 =? b+n)eqn:he;try discriminate;apply Nat.eqb_eq in he;subst n0.
    cbn[readAt closeN interp placeholderValues];rewrite SpineModel.apps_append;cbn[SpineModel.apps].
    pose proof(IHn e1 b c us hr d base)as hp;cbn[readAt interp]in hp;rewrite <-hp;reflexivity.
Qed.
Definition ImageLaw f b n d base:=forall c us h,f c us=Some h ->
  SpineModel.apps(interp cval env phi base(EConst c us))(placeholderValues d b n base)=interp cval env phi base(readAt d h).
Lemma hit_read:forall f b n d base,ImageLaw f b n d base->forall e h,appHole f b n e=Some h ->
  interp cval env phi base(readAt d e)=interp cval env phi base(readAt d h).
Proof.
  intros f b n d base hl e h hh;destruct(appHole_origin f b n e h hh)as[c[us[hp hf]]].
  rewrite(phApp_read n e b c us hp d base);apply hl;exact hf.
Qed.
Theorem replaceApps_read:forall f b n d base,
  (forall c us h,f c us=Some h->bvarBound h=0)->ImageLaw f b n d base->
  forall e k rho,ShiftFrame k rho base ->
  interp cval env phi rho(closeN d k(replaceApps f b n e))=interp cval env phi rho(closeN d k e).
Proof.
  intros f b n d base hclosed hl e;induction e;intros k rho hr;cbn[replaceApps closeN interp];try reflexivity.
  - destruct(appHole f b n(EConst n0 l))as[h|]eqn:hh;[|reflexivity].
    destruct(appHole_origin f b n(EConst n0 l)h hh)as[c[us[hp hf]]].
    rewrite(interp_closeN_shift h d(hclosed c us h hf)k rho base hr).
    symmetry;apply(hit_read f b n d base hl(EConst n0 l)h hh).
  - destruct(appHole f b n(EApp e1 e2))as[h|]eqn:hh.
    + destruct(appHole_origin f b n(EApp e1 e2)h hh)as[c[us[hp hf]]].
      rewrite(interp_closeN_shift h d(hclosed c us h hf)k rho base hr).
      change(interp cval env phi base(readAt d h)=interp cval env phi rho(closeN d k(EApp e1 e2))).
      rewrite(interp_closeN_shift(EApp e1 e2)d(phApp_closed n(EApp e1 e2)b c us hp)k rho base hr).
      symmetry;apply(hit_read f b n d base hl(EApp e1 e2)h hh).
    + cbn[closeN interp];rewrite(IHe1 k rho hr),(IHe2 k rho hr);reflexivity.
  - rewrite(IHe1 k rho hr);apply lamV_congr;intros x hx;apply IHe2;apply shiftFrame_push;exact hr.
  - rewrite(IHe1 k rho hr);apply piV_congr;intros x hx;apply IHe2;apply shiftFrame_push;exact hr.
  - rewrite(IHe2 k rho hr);apply IHe3;apply shiftFrame_push;exact hr.
  - rewrite(IHe k rho hr);reflexivity.
Qed.
Theorem replaceApps_readAt:forall f b n d base,
  (forall c us h,f c us=Some h->bvarBound h=0)->ImageLaw f b n d base->forall e,
  interp cval env phi base(readAt d(replaceApps f b n e))=interp cval env phi base(readAt d e).
Proof. intros;eapply replaceApps_read;eauto;apply shiftFrame_zero. Qed.
End Reading.
End WholeApplicationReading.
Print Assumptions WholeApplicationReading.replaceApps_readAt.
