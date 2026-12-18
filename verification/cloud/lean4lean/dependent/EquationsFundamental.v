(** Fundamental theorem for the syntactic base. A valuation over D
    assigns a displayed value to each variable after substitution.
    Equal substitutions share one displayed assignment. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes EquationsEval EquationsSyntax
  EquationsSubst NestCodes NestUnquote NestFamily NestPi StratProbe.
Import ListNotations.
Set Implicit Arguments.

Section Fundamental.
Context {V : Type} `{ST : SetTheory V}.
Variable dec : forall P : Prop, {P} + {~ P}.
Variable U : nat.
Variable D : list VExpr.
Variable test : PiProbe U D.
Hypothesis HD : VCtxWF venv_empty U D.
Local Abbreviation J := (VIsDefEq venv_empty U D).
Local Abbreviation Has := (VHasType venv_empty U D).
Local Abbreviation W := (VCtxSubstEq venv_empty U D).
Local Abbreviation E := (@evalAt V ST dec U D test).
Local Abbreviation F := (@familyAt V ST dec U D).
Local Abbreviation Strong := (VIsDefEqStrong venv_empty U).

Definition values (G : list VExpr) (s : VSubst) (rho : nat -> V) :=
  forall i A, VLookup G i A -> instanceOf (s i) (E s rho A) (rho i).

Record related (G : list VExpr) (s t : VSubst) (rho : nat -> V) : Prop := {
  left_sub : W s t G;
  right_sub : W t s G;
  left_val : values G s rho;
  right_val : values G t rho
}.

Lemma related_left {G s t rho} : related G s t rho -> related G s s rho.
Proof.
  intros [Hs _ Hr _]. constructor; try assumption; exact (VCtxSubstEq_left Hs).
Qed.

Lemma related_swap {G s t rho} : related G s t rho -> related G t s rho.
Proof. intros [H1 H2 H3 H4]; constructor; assumption. Qed.

Lemma values_cons {G A s rho x xr} :
  values G s rho -> instanceOf x (E s rho A) xr ->
  values (A :: G) (vsubst_cons s x) (pointPush xr rho).
Proof.
  intros Hr Hx i B Hl. inversion Hl; subst; rewrite evalAt_lift.
  - exact Hx.
  - apply Hr. assumption.
Qed.

Lemma substEq {G s t rho e e' A} (R : related G s t rho) (H : Strong G e e' A) :
  J (vsubst s e) (vsubst t e') (vsubst s A).
Proof.
  exact (VIsDefEq_substDF VEnvWF_empty HD (left_sub R) (VIsDefEqStrong_defeq H)).
Qed.

Lemma substLeft {G s t rho e e' A} (R : related G s t rho) (H : Strong G e e' A) :
  Has (vsubst s e) (vsubst s A).
Proof. exact (VIsDefEq_refl_l (substEq R H)). Qed.

Definition realizes G e e' A :=
  forall s t rho, related G s t rho ->
    E s rho e = E t rho e' /\
    instanceOf (vsubst s e) (E s rho A) (E s rho e) /\
    exists n, E s rho A ∈ˢ F (vsubst s A) n.

Lemma type_realizes {G s t rho A A' u} (R : related G s t rho)
    (H : Strong G A A' (VSort u)) (IH : realizes G A A' (VSort u)) :
  E s rho A ∈ˢ F (vsubst s A) (valueLevel u).
Proof.
  pose proof (proj1 (proj2 (IH _ _ _ R))) as Hm.
  unfold instanceOf in Hm. cbn [evalAt] in Hm.
  rewrite (syntaxSort_decode dec (substLeft R H)) in Hm. exact Hm.
Qed.

Lemma related_cons {G s t rho A u x y xr} (R : related G s t rho)
    (H : Strong G A A (VSort u)) (IH : realizes G A A (VSort u)) :
  J x y (vsubst s A) -> instanceOf x (E s rho A) xr ->
  related (A :: G) (vsubst_cons s x) (vsubst_cons t y) (pointPush xr rho).
Proof.
  intros Hxy Hxr. pose proof (VIsDefEqStrong_defeq H) as HA.
  constructor.
  - exact (VCtxSubstEq_cons_explicit (left_sub R) HA Hxy).
  - exact (VCtxSubstEq_cons_explicit (right_sub R) HA
             (VDF_defeqDF (substEq R H) (VDF_symm Hxy))).
  - exact (values_cons (left_val R) Hxr).
  - apply values_cons; [exact (right_val R)|].
    rewrite <- (proj1 (IH _ _ _ R)). unfold instanceOf.
    rewrite <- (family_congr dec (type_realizes R H IH) Hxy). exact Hxr.
Qed.

Lemma realizes_left {G e e' A} : realizes G e e' A -> realizes G e e A.
Proof.
  intros IH s t rho R. destruct (IH _ _ _ R) as [E1 Hrest].
  split; [|exact Hrest]. rewrite E1. symmetry.
  exact (proj1 (IH _ _ _ (related_left (related_swap R)))).
Qed.

Lemma valid_body {G s t rho A B B' u v} (R : related G s t rho)
    (HA : Strong G A A (VSort u)) (IHA : realizes G A A (VSort u))
    (HB : Strong (A :: G) B B' (VSort v)) (IHB : realizes (A :: G) B B' (VSort v)) :
  validBody dec U D (vsubst s A) (vsubst (vsubst_lift s) B) (E s rho A)
    (fun x xr => E (vsubst_cons s x) (pointPush xr rho) B) (valueLevel v).
Proof.
  intros x y Hxy xr Hxr. rewrite vinst_vlift_cons.
  pose proof (related_cons (related_left R) HA IHA Hxy Hxr) as R'.
  split.
  - exact (proj1 (realizes_left IHB R')).
  - exact (type_realizes R' HB IHB).
Qed.

Lemma liftSub {G s t rho A B B' T u} (R : related G s t rho)
    (HA : Strong G A A (VSort u)) (HB : Strong (A :: G) B B' T) :
  VIsDefEq venv_empty U (vsubst s A :: D)
     (vsubst (vsubst_lift s) B) (vsubst (vsubst_lift t) B')
     (vsubst (vsubst_lift s) T).
Proof.
  apply (VIsDefEq_substDF (Gamma:=A :: G) VEnvWF_empty).
  - split; [exact HD|]. exists u. exact (substLeft R HA).
  - exact (VCtxSubstEq_lift (VEnvWF_closed VEnvWF_empty)
            (left_sub R) (VIsDefEqStrong_defeq HA)).
  - exact (VIsDefEqStrong_defeq HB).
Qed.

Lemma family_transport {A B u ar n} :
  J A B (VSort u) -> ar ∈ˢ F A n -> ar ∈ˢ F B n.
Proof.
  intros H HA. unfold familyAt in *. rewrite <- (raw_congr H).
  rewrite <- (famUniverse_congr (n:=n) (X:=raw U D A) (same_congr dec H)).
  exact HA.
Qed.

Lemma strong_left {G e e' A} : Strong G e e' A -> Strong G e e A.
Proof. apply VIsDefEqStrong_refl_l. Qed.

Lemma strong_symm {G e e' A} (H : Strong G e e' A) :
  realizes G e e' A -> realizes G e' e A.
Proof.
  intros IH s t rho R. destruct (IH _ _ _ (related_left R)) as [E1 [Hm [n Hn]]].
  split; [symmetry; exact (proj1 (IH _ _ _ (related_swap R)))|].
  split; [|now exists n]. rewrite <- E1. unfold instanceOf.
  rewrite <- (family_congr dec Hn (substEq (related_left R) H)). exact Hm.
Qed.

Lemma realizes_type {G s t rho e e' A} (R : related G s t rho)
    (IH : realizes G e e' A) :
  exists n, E s rho A ∈ˢ F (vsubst s A) n.
Proof. exact (proj2 (proj2 (IH _ _ _ R))). Qed.

Lemma realizes_term {G s t rho e e' A} (R : related G s t rho)
    (IH : realizes G e e' A) :
  instanceOf (vsubst s e) (E s rho A) (E s rho e).
Proof. exact (proj1 (proj2 (IH _ _ _ R))). Qed.

Theorem evalAt_strong {G e e' A} : Strong G e e' A -> realizes G e e' A.
Proof.
  intro H. induction H as
    [G i A u Hlk Hu HA IHA
    |G e e' A H IH
    |G e1 e2 e3 A H1 IH1 H2 IH2
    |G l l' Hl Hl' He
    |G c ci us us' u Hc
    |G A B f f' a a' u v Hu Hv HA IHA HB IHB Hf IHf Ha IHa HT IHT
    |G A A' B b b' u v Hu Hv HA IHA HB IHB HB' IHB' Hb IHb Hb' IHb'
    |G A A' B B' u v Hu Hv HA IHA HB IHB HB' IHB'
    |G e1 e2 A B u Hu HA IHA He IHe
    |G A B b a u v Hu Hv HA IHA HB IHB Hb IHb Ha IHa HT IHT HE IHE
    |G A B e u v Hu Hv HA IHA HB IHB HB' IHB' He IHe He' IHe' HA' IHA'
    |G p h h' Hp IHp Hh IHh Hh' IHh'
    |G df us u Hdf];
    intros s t rho R; pose proof (related_left R) as L.
  - split; [reflexivity|]. split; [exact (left_val R Hlk)|].
    exists (valueLevel u). exact (type_realizes R HA IHA).
  - exact (strong_symm H IH R).
  - destruct (IH1 _ _ _ R) as [E1 Hm]. split; [|exact Hm].
    rewrite E1. exact (proj1 (IH2 _ _ _ (related_left (related_swap R)))).
  - split.
    + apply syntaxSort_congr; [now apply VDF_sortDF|exact He].
    + split.
      * unfold instanceOf. cbn [evalAt vsubst].
        rewrite (syntaxSort_decode dec (@VHasType_sort venv_empty U D l Hl)).
        apply syntaxSort_in.
      * exists (S (valueLevel (VLSucc l))). apply syntaxSort_in.
  - discriminate Hc.
  - split.
    + cbn [evalAt]. rewrite <- (proj1 (IHf _ _ _ R)), <- (proj1 (IHa _ _ _ R)).
      exact (syntaxApp_congr dec test (substLeft R Hf) (realizes_term R IHf) (substEq R Ha)).
    + split.
      * rewrite evalAt_inst. exact (syntaxApp_in dec test (substLeft R Hf)
          (realizes_term R IHf) (substLeft R Ha) (realizes_term R IHa)).
      * exists (valueLevel v). exact (type_realizes R HT IHT).
  - pose proof (strong_left HA) as HA0. pose proof (realizes_left IHA) as IHA0.
    pose proof (valid_body R HA0 IHA0 HB IHB) as HBv.
    pose proof (type_realizes R HA IHA) as HAv.
    split.
    + apply (syntaxLam_congr dec (substEq R HA) (proj1 (IHA _ _ _ R))).
      intros x Hx xr Hxr. exact (proj1 (IHb _ _ _ (related_cons R HA0 IHA0 Hx Hxr))).
    + split.
      * pose proof (VIsDefEq_refl_l (liftSub R HA0 Hb)) as Hbs.
        pose proof (VDF_lamDF (substLeft R HA) Hbs) as Hlam.
        cbn [evalAt vsubst]. apply (syntaxLam_in test Hbs Hlam HAv HBv).
        intros x y Hxy xr Hxr. rewrite vinst_vlift_cons.
        pose proof (related_cons L HA0 IHA0 Hxy Hxr) as R'.
        split; [exact (proj1 (realizes_left IHb R'))|exact (realizes_term R' IHb)].
      * exists (imaxNat (valueLevel u) (valueLevel v)). exact (syntaxPi_in test HAv HBv).
  - pose proof (strong_left HA) as HA0. pose proof (realizes_left IHA) as IHA0.
    split.
    + apply (syntaxPi_congr dec test HD (substEq R HA) (liftSub R HA0 HB) (proj1 (IHA _ _ _ R))).
      intros x Hx xr Hxr. exact (proj1 (IHB _ _ _ (related_cons R HA0 IHA0 Hx Hxr))).
    + split.
      * unfold instanceOf. cbn [evalAt vsubst].
        rewrite (syntaxSort_decode dec (VDF_forallEDF (substLeft R HA)
          (VIsDefEq_refl_l (liftSub R HA0 HB)))).
        replace (valueLevel (VLIMax u v)) with (imaxNat (valueLevel u) (valueLevel v))
          by (unfold valueLevel; cbn [vlevel_eval]; destruct (vlevel_eval [] v); reflexivity).
        exact (syntaxPi_in test (type_realizes R HA IHA) (valid_body R HA0 IHA0 HB IHB)).
      * exists (S (valueLevel (VLIMax u v))). apply syntaxSort_in.
  - split; [exact (proj1 (IHe _ _ _ R))|].
    rewrite <- (proj1 (IHA _ _ _ L)). split; [exact (realizes_term R IHe)|].
    exists (valueLevel u). exact (family_transport (substEq L HA) (type_realizes L HA IHA)).
  - assert (Eb : E s rho (VApp (VLam A b) a) = E s rho (vinst0 b a)).
    { rewrite evalAt_inst. exact (syntaxBeta dec (b:=fun x xr =>
        E (vsubst_cons s x) (pointPush xr rho) b) (substLeft R Ha) (realizes_term R IHa)). }
    split; [rewrite Eb; exact (proj1 (IHE _ _ _ R))|].
    split; [|exact (realizes_type R IHE)].
    rewrite Eb. pose proof (type_realizes R HT IHT) as Hm.
    pose proof (VDF_beta (VIsDefEqStrong_defeq Hb) (VIsDefEqStrong_defeq Ha)) as Hbeta.
    pose proof (VIsDefEq_subst VEnvWF_empty HD (left_sub L) Hbeta) as Hs.
    unfold instanceOf. rewrite (family_congr dec Hm Hs). exact (realizes_term R IHE).
  - pose proof (valid_body R HA IHA HB IHB) as HBv.
    assert (Ee : E s rho (VLam A (VApp (vlift e) (VBVar 0))) = E s rho e).
    { transitivity (syntaxLam dec U D (vsubst s A) (E s rho A) (syntaxApp (E s rho e))).
      - apply syntaxLam_ext. intros x xr. cbn [evalAt vsubst pointPush vsubst_cons].
        f_equal. apply evalAt_lift.
      - exact (syntaxEta test (substLeft R He) (realizes_term R IHe) HBv). }
    split; [rewrite Ee; exact (proj1 (IHe _ _ _ R))|].
    split; [|exact (realizes_type R IHe)].
    rewrite Ee. destruct (realizes_type R IHe) as [n Hn].
    pose proof (VDF_eta (VIsDefEqStrong_defeq He)) as Heta.
    pose proof (VIsDefEq_subst VEnvWF_empty HD (left_sub L) Heta) as Hs.
    unfold instanceOf. rewrite (family_congr dec Hn Hs). exact (realizes_term R IHe).
  - pose proof (type_realizes R Hp IHp) as Hm.
    pose proof (proj2 (family_fibre dec Hm (substLeft R Hh)) eq_refl) as Hz.
    pose proof (proj2 (family_fibre dec Hm (substLeft R Hh')) eq_refl) as Hz'.
    split; [|exact (proj2 (IHh _ _ _ R))]. rewrite <- (proj1 (IHh' _ _ _ R)).
    rewrite (eq_pt_of_mem_univ_zero Hz (realizes_term R IHh)).
    symmetry. exact (eq_pt_of_mem_univ_zero Hz' (realizes_term R IHh')).
  - exact (False_rect _ Hdf).
Qed.

(** Every well-typed syntactic substitution can be displayed. The
    syntactic index need not be an inhabitant of a closed type. In
    particular we can always display the identity over D. *)
Theorem related_exists {G s} : W s s G -> exists rho, related G s s rho.
Proof.
  revert s. induction G as [|A G IH]; intros s Hs.
  - exists (fun _ => pt). constructor; try exact Hs;
      intros i B H; inversion H.
  - inversion Hs as [|s1 s2 G' A' u Htail HA Hx]; subst.
    destruct (IH _ Htail) as [rho R].
    pose proof (VIsDefEq_strong VEnvWF_empty (VCtxSubstEq_wf Htail) HA) as H.
    pose proof (type_realizes R H (evalAt_strong H)) as Hm.
    pose proof (proj1 (family_fibre dec Hm Hx)) as Hf.
    set (xr := chosen (fibre (E (vsubst_tail s) rho A) (vsubst_head s))).
    assert (Hxr : instanceOf (vsubst_head s) (E (vsubst_tail s) rho A) xr).
    { exact (proj1 (proj2 (in_pointed Hf))). }
    exists (pointPush xr rho).
    assert (Hv : values (A :: G) s (pointPush xr rho)).
    { intros i B Hl. inversion Hl; subst.
      - change (instanceOf (vsubst_head s) (E s (pointPush xr rho) (vlift A)) xr).
        rewrite vlift_eq_vlift'. replace (E s (pointPush xr rho) (vlift' (VLSkip VLRefl) A))
          with (E (vsubst_tail s) rho A).
        + exact Hxr.
        + symmetry. apply evalAt_lift'; intro j; reflexivity.
      - rewrite vlift_eq_vlift'. erewrite evalAt_lift' with
          (s:=vsubst_tail s) (rho:=rho); try (intro j; reflexivity).
        apply (left_val R). assumption. }
    constructor; assumption.
Qed.

Theorem evalAt_defeq {G s t rho e e' A} (R : related G s t rho)
    (H : VIsDefEq venv_empty U G e e' A) :
  E s rho e = E t rho e'.
Proof.
  exact (proj1 (evalAt_strong (VIsDefEq_strong VEnvWF_empty
    (VCtxSubstEq_wf (left_sub R)) H) R)).
Qed.
End Fundamental.
Print Assumptions evalAt_strong.
Print Assumptions related_exists.
Print Assumptions evalAt_defeq.
