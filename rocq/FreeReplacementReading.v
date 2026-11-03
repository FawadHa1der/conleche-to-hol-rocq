(** The second stage of nestCrest: replacing canonical placeholder free
    variables with the actual parameter/hole expressions. Both sides use
    explicit closeN readings; source and target depths may differ. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping ReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module FreeVariableReplacementReading.
Import BlockInstallation BlockPositivity OpenTyping WholeApplicationReading.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition BoundFrame k(rho rho':nat->V):=forall i,i<k->rho i=rho' i.
Lemma boundFrame_push:forall k rho rho',BoundFrame k rho rho'->forall x,BoundFrame(S k)(push x rho)(push x rho').
Proof. intros k rho rho' hr x[|i]hi;[reflexivity|apply hr;lia]. Qed.
Definition FreeImageLaw f ds dt(source target:nat->V):=forall i,i<ds->
  (match f i with Some h=>interp cval env phi target(readAt dt h)|None=>target(dt-1-i)end)=source(ds-1-i).
Theorem replaceFVars_read:forall f ds dt source target,
  (forall i h,f i=Some h->bvarBound h=0)->FreeImageLaw f ds dt source target->
  forall e k rho rho',fvarRange e<=ds->bvarBound e<=k->
  ShiftFrame k rho source->ShiftFrame k rho' target->BoundFrame k rho rho'->
  interp cval env phi rho'(closeN dt k(replaceFVars f e))=interp cval env phi rho(closeN ds k e).
Proof.
  intros f ds dt source target hclosed hl e;induction e;intros k rho rho' hf hb hs ht hr;
    cbn[replaceFVars closeN interp];try reflexivity.
  - symmetry;apply hr;simpl in hb;lia.
  - destruct(f n)as[h|]eqn:hh.
    + rewrite(interp_closeN_shift cval env phi h dt(hclosed n h hh)k rho' target ht).
      rewrite(hs(ds-1-n));specialize(hl n ltac:(simpl in hf;lia));rewrite hh in hl;exact hl.
    + cbn[closeN interp];rewrite(ht(dt-1-n)),(hs(ds-1-n));specialize(hl n ltac:(simpl in hf;lia));rewrite hh in hl;exact hl.
  - simpl in hf,hb;rewrite(IHe1 k rho rho' ltac:(lia)ltac:(lia)hs ht hr),(IHe2 k rho rho' ltac:(lia)ltac:(lia)hs ht hr);reflexivity.
  - simpl in hf,hb;rewrite(IHe1 k rho rho' ltac:(lia)ltac:(lia)hs ht hr);apply lamV_congr;intros x hx.
    apply IHe2;try lia;[apply shiftFrame_push;exact hs|apply shiftFrame_push;exact ht|apply boundFrame_push;exact hr].
  - simpl in hf,hb;rewrite(IHe1 k rho rho' ltac:(lia)ltac:(lia)hs ht hr);apply piV_congr;intros x hx.
    apply IHe2;try lia;[apply shiftFrame_push;exact hs|apply shiftFrame_push;exact ht|apply boundFrame_push;exact hr].
  - simpl in hf,hb;rewrite(IHe2 k rho rho' ltac:(lia)ltac:(lia)hs ht hr);apply IHe3;try lia;
    [apply shiftFrame_push;exact hs|apply shiftFrame_push;exact ht|apply boundFrame_push;exact hr].
  - rewrite(IHe k rho rho' hf hb hs ht hr);reflexivity.
Qed.
Theorem replaceFVars_readAt:forall f ds dt source target,
  (forall i h,f i=Some h->bvarBound h=0)->FreeImageLaw f ds dt source target->
  forall e,fvarRange e<=ds->bvarBound e=0->
  interp cval env phi target(readAt dt(replaceFVars f e))=interp cval env phi source(readAt ds e).
Proof.
  intros f ds dt source target hc hl e hf hb;eapply replaceFVars_read;eauto;try(apply shiftFrame_zero);unfold BoundFrame;intros;lia.
Qed.
Definition imageFrame dt(target:nat->V)(images:list Expr)i:=interp cval env phi target(readAt dt(nth(length images-1-i)images(ESort LZero))).
Lemma keyMap_append:forall ds holes i,nestKeyMap ds holes i=nth_error(ds++holes)i.
Proof.
  intros ds holes i;unfold nestKeyMap;destruct(i <? length ds)eqn:hi.
  - apply Nat.ltb_lt in hi;symmetry;apply nth_error_app1;exact hi.
  - apply Nat.ltb_ge in hi;symmetry;apply nth_error_app2;exact hi.
Qed.
Theorem keyMap_imageLaw:forall ds holes dt target,
  FreeImageLaw(nestKeyMap ds holes)(length(ds++holes))dt(imageFrame dt target(ds++holes))target.
Proof.
  intros ds holes dt target i hi;rewrite keyMap_append;destruct(nth_error(ds++holes)i)as[e|]eqn:he.
  - unfold imageFrame;replace(length(ds++holes)-1-(length(ds++holes)-1-i))with i by lia.
    rewrite(nth_error_nth(ds++holes)i(ESort LZero)he);reflexivity.
  - apply nth_error_None in he;lia.
Qed.
Theorem keyMap_readAt:forall ds holes dt target e,
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange e<=length(ds++holes)->bvarBound e=0->
  interp cval env phi target(readAt dt(replaceFVars(nestKeyMap ds holes)e))=
  interp cval env phi(imageFrame dt target(ds++holes))(readAt(length(ds++holes))e).
Proof.
  intros ds holes dt target e hc hf hb;apply replaceFVars_readAt;[|apply keyMap_imageLaw|exact hf|exact hb].
  intros i h hh;apply hc;eapply nth_error_In;rewrite <-keyMap_append;exact hh.
Qed.
End Reading.
End FreeVariableReplacementReading.
Print Assumptions FreeVariableReplacementReading.keyMap_readAt.
