(** The output of an accepted flat positivity derivation reads as the
    input type. This transports walked field semantics onto the normalized
    telescope actually retained by the installer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc.
Import ListNotations.
Unset Implicit Arguments.
Module FlatPositivityReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Theorem flatD_typeReading : forall ops ctx prog, WhnfTypeReading cval env phi ops ->
  forall d kb e kind nf, FlatD ops env ctx prog d kb e kind nf -> Scoped d e ->
  forall rho, TypeAt cval env phi rho d e -> TypeAt cval env phi rho d nf /\
    interp cval env phi rho(readAt d e)=interp cval env phi rho(readAt d nf).
Proof.
  intros ops ctx prog hwh d kb e kind nf hd; induction hd; intros hs rho ht.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e); [exact(proj2(hwh dep e w hs H0)rho ht)|auto].
  - pose proof(proj1(hwh dep e(EForall a b)hs H0))as hscope.
    destruct(proj2(hwh dep e(EForall a b)hs H0)rho ht)as[htpi hepi].
    pose proof(scoped_open_body dep a b hscope)as hopen.
    pose proof(FlatPositivityAcc.flatD_normal_scoped C M H cval env phi ops ctx prog hwh _ _ _ _ _ hd hopen)as hnf.
    assert (hb : readAt(S dep)(instantiate1 b(EFVar dep a)0)=closeN dep 1 b).
    { apply closeN_open_binder; destruct hscope; simpl in *; lia. }
    assert (hn : closeN dep 1(abstract1 nf dep 0)=readAt(S dep)nf) by (apply closeN_abstract1; exact(proj1 hnf)).
    destruct htpi as [hwpi htypi]; unfold readAt in hwpi; cbn [closeN WellDenoted] in hwpi.
    destruct hwpi as [hwa [hta [hwb htb]]].
    assert (htbody : forall x, x ∈ˢ interp cval env phi rho(readAt dep a) ->
      TypeAt cval env phi(push x rho)(S dep)nf /\
      interp cval env phi(push x rho)(closeN dep 1 b)=interp cval env phi(push x rho)(readAt(S dep)nf)).
    { intros x hx; specialize(IHhd hopen(push x rho)); assert(hi : TypeAt cval env phi(push x rho)(S dep)(instantiate1 b(EFVar dep a)0)).
      { unfold TypeAt; rewrite hb; split; [apply hwb|apply htb]; exact hx. }
      specialize(IHhd hi); rewrite hb in IHhd; exact IHhd. }
    split.
    + split.
      * unfold readAt; cbn [closeN WellDenoted]; rewrite hn; split; [exact hwa|split; [exact hta|split]].
        -- intros x hx; exact(proj1(proj1(htbody x hx))).
        -- intros x hx; exact(proj2(proj1(htbody x hx))).
      * apply (@IsTy_piV V ST).
    + rewrite hepi; unfold readAt; cbn [closeN interp]; rewrite hn; apply (@piV_congr V ST).
      intros x hx; exact(proj2(htbody x hx)).
  - exact(proj2(hwh dep e w hs H0)rho ht).
Qed.
Theorem flatD_reading : forall ops ctx prog, WhnfTypeReading cval env phi ops ->
  forall d kb e kind nf, FlatD ops env ctx prog d kb e kind nf -> Scoped d e ->
  forall r, GradedOn cval env phi r d e ->
  forall rho rho',r rho rho' ->
    interp cval env phi rho(readAt d e)=interp cval env phi rho(readAt d nf) /\
    interp cval env phi rho'(readAt d e)=interp cval env phi rho'(readAt d nf).
Proof.
  intros ops ctx prog hwh d kb e kind nf hd hs r hg rho rho' hr; destruct(hg rho rho' hr)as[ht ht']; split.
  - exact(proj2(flatD_typeReading ops ctx prog hwh d kb e kind nf hd hs rho ht)).
  - exact(proj2(flatD_typeReading ops ctx prog hwh d kb e kind nf hd hs rho' ht')).
Qed.
End Derived.
End FlatPositivityReading.
Print Assumptions FlatPositivityReading.flatD_typeReading.
