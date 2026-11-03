(** Identity-wrapper lambda telescopes used by the actual fast proof reader.
    Their source beta reductions preserve frames and annotation contexts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity PropRead
  OpenSyntaxFacts OpenTyping SourceFrame SourceClaims SourceReduction SourceSpines SourceWhnf.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIdentitySpines.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame.
Lemma instantiate1_closed:forall e v k,bvarBound e<=k->instantiate1 e v k=e.
Proof.
  induction e;intros v k hb;cbn[bvarBound]in hb;cbn[instantiate1];try reflexivity.
  - assert(hne:(n=?k)=false)by(apply Nat.eqb_neq;lia);assert(hlo:(k <? n)=false)by(apply Nat.ltb_ge;lia);rewrite hne,hlo;reflexivity.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2|apply IHe3];lia.
  - f_equal;apply IHe;lia.
Qed.
Inductive IsLams : nat->Expr->Expr->Prop :=
  | lams_zero : forall e, IsLams 0 e e
  | lams_succ : forall n A b body, IsLams n b body -> IsLams (S n) (ELam A b) body.
Lemma projection : forall e k0 k j, PropRead.lamProj k0 e=Some(k,j) ->
  exists n, k=k0+n /\ IsLams n e (EBVar j) /\ j<k.
Proof.
  induction e; intros k0 k j hp; cbn [PropRead.lamProj] in hp; try discriminate.
  - destruct (n <? k0) eqn:hn; [|discriminate]; inversion hp; subst.
    exists 0; split; [lia|split; [constructor|apply Nat.ltb_lt; exact hn]].
  - destruct (IHe2 (S k0) k j hp) as [r [hk [hl hj]]].
    exists (S r); split; [lia|split; [constructor; exact hl|exact hj]].
Qed.
Lemma instantiate : forall n e body, IsLams n e body -> forall v k,
  IsLams n (instantiate1 e v k) (instantiate1 body v (k+n)).
Proof.
  intros n e body h; induction h; intros v k; cbn [instantiate1].
  - rewrite Nat.add_0_r; constructor.
  - constructor; replace (k+S n) with (S k+n) by lia; apply IHh.
Qed.
Lemma levels : forall n e body, IsLams n e body -> forall ps us,
  IsLams n (instantiateLevels ps us e) (instantiateLevels ps us body).
Proof. intros n e body h; induction h; intros; cbn [instantiateLevels]; constructor; auto. Qed.
Section Reductions.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Theorem closed : forall args n e body d,
  IsLams n e body -> length args=n -> bvarBound body=0 ->
  SourceClaims.Red env m phi d (mkAppN e args) body.
Proof.
  induction args as [|a args ih]; intros n e body d hl hn hb.
  - cbn in hn; subst n; inversion hl; subst; apply SourceReduction.refl.
  - cbn in hn; subst n; inversion hl as [|n' A b bod hl']; subst; cbn [mkAppN].
    eapply SourceReduction.trans.
    + apply SourceWhnf.app_args,SourceReduction.beta.
    + apply ih with (n:=length args); [|reflexivity|exact hb].
      pose proof (instantiate _ _ _ hl' a 0) as hi.
      rewrite (instantiate1_closed body a (0+length args)) in hi by lia; exact hi.
Qed.
Theorem projected : forall args n j e d,
  IsLams n e (EBVar j) -> length args=n -> j<n ->
  Forall (fun a=>bvarBound a=0) args ->
  SourceClaims.Red env m phi d (mkAppN e args) (nth (n-1-j) args e).
Proof.
  induction args as [|a args ih]; intros n j e d hl hn hj ha.
  - cbn in hn; lia.
  - cbn in hn; subst n; inversion hl as [|n' A b bod hl']; subst; inversion ha as [|? ? hba hbs]; subst.
    pose proof (instantiate _ _ _ hl' a 0) as hi; cbn [Nat.add instantiate1] in hi.
    destruct (j =? length args) eqn:he.
    + apply Nat.eqb_eq in he; subst j.
      replace (S(length args)-1-length args) with 0 by lia; cbn [nth mkAppN].
      eapply SourceReduction.trans; [apply SourceWhnf.app_args,SourceReduction.beta|].
      apply closed with (n:=length args); [exact hi|reflexivity|exact hba].
    + apply Nat.eqb_neq in he.
      assert (hjlt : j<length args) by lia.
      assert (hlt : (length args <? j)=false) by (apply Nat.ltb_ge; lia).
      rewrite hlt in hi.
      replace (S(length args)-1-j) with (S(length args-1-j)) by lia; cbn [nth mkAppN].
      eapply SourceReduction.trans; [apply SourceWhnf.app_args,SourceReduction.beta|].
      rewrite nth_indep with (d':=instantiate1 b a 0) by lia.
      exact (ih (length args) j (instantiate1 b a 0) d hi eq_refl hjlt hbs).
Qed.
End Reductions.
End SourceIdentitySpines.
Print Assumptions SourceIdentitySpines.projected.
