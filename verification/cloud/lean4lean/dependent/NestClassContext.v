(** Congruence of all three observations at the ConLeche boundary.
    The syntactic contexts may contain repeated holes, including under
    arbitrary binders. Plugging is literal replacement. In the uses
    below the plugged expressions are closed. *)
From Stdlib Require Import List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Plug (p q : Expr) : Expr -> Expr -> Prop :=
| plug_hole : Plug p q p q
| plug_keep t : Plug p q t t
| plug_fvar i A B : Plug p q A B -> Plug p q (EFVar i A) (EFVar i B)
| plug_app f g a b : Plug p q f g -> Plug p q a b -> Plug p q (EApp f a) (EApp g b)
| plug_lam A B f g : Plug p q A B -> Plug p q f g -> Plug p q (ELam A f) (ELam B g)
| plug_pi A B f g : Plug p q A B -> Plug p q f g -> Plug p q (EForall A f) (EForall B g)
| plug_let A B x y f g : Plug p q A B -> Plug p q x y -> Plug p q f g ->
    Plug p q (ELet A x f) (ELet B y g)
| plug_proj n i x y : Plug p q x y -> Plug p q (EProj n i x) (EProj n i y).

Lemma plug_sym p q t u : Plug p q t u -> Plug q p u t.
Proof. induction 1; constructor; assumption. Qed.

Section Obs.
Context {V : Type} {ST : SetTheory V}.
Variable cval : Name -> (Name -> nat) -> V.
Variable D : Env.
Variable phi : Name -> nat.
Local Abbreviation den := (interp cval D phi).
Local Abbreviation wd := (WellDenoted cval D phi).
Local Abbreviation reads := (Denotes cval D phi).

Record SameObs (p q : Expr) : Prop := {
  same_value : forall rho, den rho p = den rho q;
  same_well : forall rho, wd rho p <-> wd rho q;
  same_reads : forall rho v, reads rho p v <-> reads rho q v
}.

Lemma same_of_value p q :
  (forall rho, den rho p = den rho q) ->
  (forall rho, wd rho p) -> (forall rho, wd rho q) ->
  SameObs p q.
Proof.
  intros e l r. constructor; [exact e|intro rho; specialize (l rho); specialize (r rho); tauto|].
  intros rho v.
  pose proof (@Denotes_of_WellDenoted V ST cval D phi p rho (l rho)) as dp.
  pose proof (@Denotes_of_WellDenoted V ST cval D phi q rho (r rho)) as dq.
  split; intro h.
  - rewrite (@Denotes_functional V ST _ _ _ _ _ _ _ h dp), (e rho). exact dq.
  - rewrite (@Denotes_functional V ST _ _ _ _ _ _ _ h dq), <- (e rho). exact dp.
Qed.

Lemma same_trans p q r : SameObs p q -> SameObs q r -> SameObs p r.
Proof.
  intros [a b c] [d e f]. constructor; intros.
  - now rewrite a, d.
  - now rewrite b, e.
  - now rewrite c, f.
Qed.

Lemma plug_value p q t u :
  SameObs p q -> Plug p q t u -> forall rho, den rho t = den rho u.
Proof.
  intros eq pl. induction pl; intro rho; cbn [interp]; try reflexivity.
  - exact (same_value eq rho).
  - now rewrite IHpl1, IHpl2.
  - rewrite IHpl1. apply lamV_congr. intros x _. apply IHpl2.
  - rewrite IHpl1. apply piV_congr. intros x _. apply IHpl2.
  - now rewrite IHpl2, IHpl3.
  - now rewrite IHpl.
Qed.

Lemma plug_well p q t u :
  SameObs p q -> Plug p q t u -> forall rho, wd rho t <-> wd rho u.
Proof.
  intros eq pl. induction pl; intro rho; cbn [WellDenoted]; try reflexivity.
  - exact (same_well eq rho).
  - now rewrite IHpl1, IHpl2, (plug_value eq pl1), (plug_value eq pl2).
  - rewrite IHpl1, (plug_value eq pl1). split;
      intros [hA [ty [ok [family [hb tb]]]]]; split; [exact hA| |exact hA|];
      split; [exact ty| |exact ty|]; split.
    + intros x hx. now apply IHpl2, ok.
    + exists family. split; [|exact tb]. intros x hx. rewrite <- (plug_value eq pl2). now apply hb.
    + intros x hx. now apply IHpl2, ok.
    + exists family. split; [|exact tb]. intros x hx. rewrite (plug_value eq pl2). now apply hb.
  - rewrite IHpl1, (plug_value eq pl1). split;
      intros [hA [ty [ok tb]]]; split; [exact hA| |exact hA|];
      split; [exact ty| |exact ty|]; split.
    + intros x hx. now apply IHpl2, ok.
    + intros x hx. rewrite <- (plug_value eq pl2). now apply tb.
    + intros x hx. now apply IHpl2, ok.
    + intros x hx. rewrite (plug_value eq pl2). now apply tb.
  - now rewrite IHpl2, (plug_value eq pl2), IHpl3.
  - now rewrite IHpl.
Qed.

Lemma plug_reads p q t u :
  (forall rho v, reads rho p v -> reads rho q v) ->
  Plug p q t u -> forall rho v, reads rho t v -> reads rho u v.
Proof.
  intros h pl. induction pl; intros rho v r.
  - now apply h.
  - exact r.
  - inversion r.
  - inversion r; subst. apply Denotes_app; auto.
  - inversion r; subst. apply Denotes_lam; auto.
  - inversion r; subst. apply Denotes_pi; auto.
  - inversion r; subst. eapply Denotes_letE; eauto.
  - inversion r; subst. eapply Denotes_proj_table; eauto.
Qed.

Theorem same_plug p q t u : SameObs p q -> Plug p q t u -> SameObs t u.
Proof.
  intros h pl. constructor.
  - exact (plug_value h pl).
  - exact (plug_well h pl).
  - intros rho v. split.
    + exact (@plug_reads _ _ _ _ (fun r x => proj1 (same_reads h r x)) pl rho v).
    + exact (@plug_reads _ _ _ _ (fun r x => proj2 (same_reads h r x)) (plug_sym pl) rho v).
Qed.
End Obs.

Print Assumptions same_of_value.
Print Assumptions same_plug.
