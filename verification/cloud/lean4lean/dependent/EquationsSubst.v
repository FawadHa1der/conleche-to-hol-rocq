(** Computation commutes with ordinary raw substitution. The probe
    always reads the syntactic Π *after* substituting its context, so
    these equalities hold without any assumption about the probe. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes EquationsEval EquationsSyntax
  NestCodes NestUnquote NestFamily NestPi StratProbe.
Import ListNotations.
Set Implicit Arguments.

Section Evaluation.
Context {V : Type} `{ST : SetTheory V}.
Variable dec : forall P : Prop, {P} + {~ P}.
Variable U : nat.
Variable D : list VExpr.
Variable test : PiProbe U D.

Fixpoint evalAt (s : VSubst) (rho : nat -> V) (e : VExpr) : V :=
  match e with
  | VBVar i => rho i
  | VSort u => syntaxSort dec U D u
  | VConst _ _ => pt
  | VApp f a => syntaxApp (evalAt s rho f) (vsubst s a) (evalAt s rho a)
  | VLam A b =>
    syntaxLam dec U D (vsubst s A) (evalAt s rho A)
      (fun x xr => evalAt (vsubst_cons s x) (pointPush xr rho) b)
  | VForallE A B =>
    syntaxPi dec test (vsubst s A) (vsubst (vsubst_lift s) B) (evalAt s rho A)
      (fun x xr => evalAt (vsubst_cons s x) (pointPush xr rho) B)
  end.

Lemma syntaxLam_ext {A ar b b'} :
  (forall x xr, b x xr = b' x xr) ->
  syntaxLam dec U D A ar b = syntaxLam dec U D A ar b'.
Proof. intro H. apply lamV_congr. intros x _. apply lamV_congr. intros xr _. apply H. Qed.

Lemma syntaxPi_ext {A B ar b b'} :
  (forall x xr, b x xr = b' x xr) ->
  syntaxPi dec test A B ar b = syntaxPi dec test A B ar b'.
Proof.
  intro H. apply famCode_congr; [tauto|]. intros f _.
  apply respPi_congr; [tauto|]. intros x _. apply piCode_congr.
  intros xr _. now rewrite H.
Qed.

Lemma evalAt_lift' e : forall l s t rho sigma,
  (forall i, t (vlift_var l i) = s i) ->
  (forall i, sigma (vlift_var l i) = rho i) ->
  evalAt t sigma (vlift' l e) = evalAt s rho e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros l s t rho sigma Ht Hs; cbn [evalAt vlift']; try reflexivity.
  - apply Hs.
  - rewrite (IHf _ _ _ _ _ Ht Hs), (IHa _ _ _ _ _ Ht Hs).
    rewrite vsubst_vlift', (vsubst_ext a (s1:=vsubst_lift_l l t) (s2:=s) Ht).
    reflexivity.
  - rewrite (IHA _ _ _ _ _ Ht Hs), vsubst_vlift'.
    rewrite (vsubst_ext A (s1:=vsubst_lift_l l t) (s2:=s) Ht).
    apply syntaxLam_ext. intros x xr. apply IHb; intros [|i]; [reflexivity|apply Ht|reflexivity|apply Hs].
  - rewrite (IHA _ _ _ _ _ Ht Hs), !vsubst_vlift'.
    rewrite (vsubst_ext A (s1:=vsubst_lift_l l t) (s2:=s) Ht).
    assert (H : vsubst_eq (vsubst_lift_l (VLCons l) (vsubst_lift t)) (vsubst_lift s)).
    { intros [|i]; [reflexivity|]. cbn [vsubst_lift_l vsubst_lift vlift_var].
      now rewrite Ht. }
    rewrite (vsubst_ext B H). apply syntaxPi_ext. intros x xr.
    apply IHB; intros [|i]; [reflexivity|apply Ht|reflexivity|apply Hs].
Qed.

Lemma evalAt_lift e s rho x xr :
  evalAt (vsubst_cons s x) (pointPush xr rho) (vlift e) = evalAt s rho e.
Proof. rewrite vlift_eq_vlift'. apply evalAt_lift'; intro i; reflexivity. Qed.

Lemma evalAt_subst e : forall r s t rho sigma,
  (forall i, vsubst s (r i) = t i) ->
  (forall i, evalAt s rho (r i) = sigma i) ->
  evalAt s rho (vsubst r e) = evalAt t sigma e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros r s t rho sigma Ht Hs; cbn [evalAt vsubst]; try reflexivity.
  - apply Hs.
  - rewrite (IHf _ _ _ _ _ Ht Hs), (IHa _ _ _ _ _ Ht Hs).
    rewrite vsubst_comp_eq, (vsubst_ext a (s1:=vsubst_comp r s) (s2:=t) Ht).
    reflexivity.
  - rewrite (IHA _ _ _ _ _ Ht Hs), vsubst_comp_eq.
    rewrite (vsubst_ext A (s1:=vsubst_comp r s) (s2:=t) Ht).
    apply syntaxLam_ext. intros x xr. apply IHb; intros [|i]; try reflexivity.
    + cbn [vsubst_lift]. rewrite vlift_vsubst, (vsubst_ext _ (vsubst_cons_tail _ _)).
      apply Ht.
    + cbn [vsubst_lift pointPush]. rewrite evalAt_lift. apply Hs.
  - rewrite (IHA _ _ _ _ _ Ht Hs), !vsubst_comp_eq.
    rewrite (vsubst_ext A (s1:=vsubst_comp r s) (s2:=t) Ht).
    rewrite (vsubst_ext B (vsubst_eq_symm (vsubst_comp_lift r s))).
    rewrite (vsubst_ext B (vsubst_lift_ext (s1:=vsubst_comp r s) (s2:=t) Ht)).
    apply syntaxPi_ext. intros x xr. apply IHB; intros [|i]; try reflexivity.
    + cbn [vsubst_lift]. rewrite vlift_vsubst, (vsubst_ext _ (vsubst_cons_tail _ _)).
      apply Ht.
    + cbn [vsubst_lift pointPush]. rewrite evalAt_lift. apply Hs.
Qed.

Lemma evalAt_inst e a s rho :
  evalAt s rho (vinst0 e a) =
  evalAt (vsubst_cons s (vsubst s a)) (pointPush (evalAt s rho a) rho) e.
Proof.
  rewrite vinst_eq_vsubst. apply evalAt_subst; intros [|i]; reflexivity.
Qed.

End Evaluation.
Print Assumptions evalAt_lift.
Print Assumptions evalAt_subst.
Print Assumptions evalAt_inst.
