(** Fundamental substitution and valuation properties of the displayed
    interpretation. All variables, including proofs, admit a lift. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes EquationsEval EquationsDisplay.
Import ListNotations.
Set Implicit Arguments.

Section Lifting.
Context {V : Type} `{ST : SetTheory V}.
Variable base test : V -> V -> Prop.
Variable ls : list nat.
Local Abbreviation val := (pointEval base ls).

Fixpoint displayEval (rho sigma : nat -> V) (e : VExpr) : V :=
  match e with
  | VBVar i => sigma i
  | VSort u => displaySort base (vlevel_eval ls u)
  | VConst _ _ => pt
  | VApp f a => displayApp (displayEval rho sigma f) (val rho a)
                            (displayEval rho sigma a)
  | VLam A b => displayLam (val rho A) (displayEval rho sigma A)
      (fun x xr => displayEval (pointPush x rho) (pointPush xr sigma) b)
  | VForallE A B => displayPi base test (val rho A) (displayEval rho sigma A)
      (fun x => val (pointPush x rho) B)
      (fun x xr => displayEval (pointPush x rho) (pointPush xr sigma) B)
  end.

Lemma displayEval_liftN e : forall k rho rho' sigma sigma',
  (forall i, rho' (vliftVar 1 i k) = rho i) ->
  (forall i, sigma' (vliftVar 1 i k) = sigma i) ->
  displayEval rho' sigma' (vliftN 1 k e) = displayEval rho sigma e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros k rho rho' sigma sigma' Hr Hs; cbn [displayEval vliftN]; try reflexivity.
  - apply Hs.
  - rewrite (IHf _ _ _ _ _ Hr Hs), (IHa _ _ _ _ _ Hr Hs).
    now rewrite (@pointEval_liftN V ST base ls a k rho rho' Hr).
  - rewrite (IHA _ _ _ _ _ Hr Hs), (@pointEval_liftN V ST base ls A k rho rho' Hr).
    apply displayLam_congr. intros x _ xr _. apply IHb;
      intros [|i]; try reflexivity;
      specialize (Hr i); specialize (Hs i); unfold vliftVar in *;
      change (S i <? S k) with (i <? k);
      destruct (i <? k); assumption.
  - rewrite (IHA _ _ _ _ _ Hr Hs), (@pointEval_liftN V ST base ls A k rho rho' Hr).
    apply displayPi_congr.
    + intros x _. apply pointEval_liftN. intros [|i]; [reflexivity|].
      specialize (Hr i). unfold vliftVar in *.
      change (S i <? S k) with (i <? k). destruct (i <? k); exact Hr.
    + intros x _ xr _. apply IHB; intros [|i]; try reflexivity;
        specialize (Hr i); specialize (Hs i); unfold vliftVar in *;
        change (S i <? S k) with (i <? k); destruct (i <? k); assumption.
Qed.

Lemma displayEval_lift e rho sigma x xr :
  displayEval (pointPush x rho) (pointPush xr sigma) (vlift e) =
  displayEval rho sigma e.
Proof. apply displayEval_liftN; intro i; reflexivity. Qed.

Lemma displayEval_subst e : forall s rho rho' sigma sigma',
  (forall i, val rho (s i) = rho' i) ->
  (forall i, displayEval rho sigma (s i) = sigma' i) ->
  displayEval rho sigma (vsubst s e) = displayEval rho' sigma' e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros s rho rho' sigma sigma' Hr Hs; cbn [displayEval vsubst]; try reflexivity.
  - apply Hs.
  - rewrite (IHf _ _ _ _ _ Hr Hs), (IHa _ _ _ _ _ Hr Hs).
    now rewrite (@pointEval_subst V ST base ls a s rho rho' Hr).
  - rewrite (IHA _ _ _ _ _ Hr Hs), (@pointEval_subst V ST base ls A s rho rho' Hr).
    apply displayLam_congr. intros x _ xr _. apply IHb;
      intros [|i]; try reflexivity; cbn [vsubst_lift pointPush].
    + rewrite pointEval_lift. apply Hr.
    + rewrite displayEval_lift. apply Hs.
  - rewrite (IHA _ _ _ _ _ Hr Hs), (@pointEval_subst V ST base ls A s rho rho' Hr).
    apply displayPi_congr.
    + intros x _. apply pointEval_subst. intros [|i]; [reflexivity|].
      cbn [vsubst_lift pointPush]. rewrite pointEval_lift. apply Hr.
    + intros x _ xr _. apply IHB; intros [|i]; try reflexivity;
        cbn [vsubst_lift pointPush].
      * rewrite pointEval_lift. apply Hr.
      * rewrite displayEval_lift. apply Hs.
Qed.

Lemma displayEval_inst e a rho sigma :
  displayEval rho sigma (vinst0 e a) =
  displayEval (pointPush (val rho a) rho) (pointPush (displayEval rho sigma a) sigma) e.
Proof.
  rewrite vinst_eq_vsubst. apply displayEval_subst; intros [|i]; reflexivity.
Qed.

Inductive displayVal : list VExpr -> (nat -> V) -> (nat -> V) -> Prop :=
| dv_nil : forall rho sigma, displayVal [] rho sigma
| dv_cons : forall G A rho sigma x xr, displayVal G rho sigma ->
    x ∈ˢ decode (val rho A) ->
    xr ∈ˢ pointFibre (displayEval rho sigma A) x ->
    displayVal (A :: G) (pointPush x rho) (pointPush xr sigma).

Lemma displayVal_base {G rho sigma} :
  displayVal G rho sigma -> pointVal base ls G rho.
Proof. induction 1; constructor; assumption. Qed.

Lemma displayEval_lookup {G i A} (H : VLookup G i A) :
  forall rho sigma, displayVal G rho sigma ->
    sigma i ∈ˢ pointFibre (displayEval rho sigma A) (rho i).
Proof.
  induction H; intros rho sigma Hr; inversion Hr; subst;
    rewrite displayEval_lift; cbn [pointPush]; auto.
Qed.

Definition displayEq G e e' A : Prop :=
  forall rho sigma, displayVal G rho sigma ->
    displayEval rho sigma e = displayEval rho sigma e' /\
    displayEval rho sigma e ∈ˢ pointFibre (displayEval rho sigma A) (val rho e).

Lemma displayEq_type {U G A A' u}
    (H : VIsDefEqStrong venv_empty U G A A' (VSort u))
    (IH : displayEq G A A' (VSort u)) {rho sigma} (Hr : displayVal G rho sigma) :
  displayed (vlevel_eval ls u) (val rho A) (displayEval rho sigma A).
Proof.
  apply (displayed_in base).
  - exact (pointEq_type (pointEq_strong (observe:=base) (ls:=ls) H) (displayVal_base Hr)).
  - exact (proj2 (IH _ _ Hr)).
Qed.

Lemma displayEq_fibre {U G A B u}
    (H : VIsDefEqStrong venv_empty U (A :: G) B B (VSort u))
    (IH : displayEq (A :: G) B B (VSort u)) {rho sigma} (Hr : displayVal G rho sigma) :
  forall x, x ∈ˢ decode (val rho A) ->
  forall xr, xr ∈ˢ pointFibre (displayEval rho sigma A) x ->
    displayed (vlevel_eval ls u) (val (pointPush x rho) B)
              (displayEval (pointPush x rho) (pointPush xr sigma) B).
Proof.
  intros x Hx xr Hxr. exact (displayEq_type H IH (dv_cons A x xr Hr Hx Hxr)).
Qed.

Local Abbreviation sound := (@pointEq_strong V ST base ls).

Lemma baseLam_in {U G A B b b' v} :
  VIsDefEqStrong venv_empty U (A :: G) B B (VSort v) ->
  VIsDefEqStrong venv_empty U (A :: G) b b' B ->
  forall rho, pointVal base ls G rho ->
  val rho (VLam A b) ∈ˢ decode (val rho (VForallE A B)).
Proof.
  intros HB Hb rho Hr. rewrite pointEval_pi. apply lamV_mem.
  - intros x Hx. exact (proj2 (sound Hb
                            (pv_cons A x Hr Hx))).
  - exact (pointEq_fibre (sound HB) Hr).
Qed.

Theorem displayEq_strong {U G e e' A} :
  VIsDefEqStrong venv_empty U G e e' A -> displayEq G e e' A.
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
    intros rho sigma Hr; pose proof (displayVal_base Hr) as Hbase.
  - split; [reflexivity|]. exact (displayEval_lookup Hlk Hr).
  - destruct (IH _ _ Hr) as [E Hm].
    rewrite <- E, <- (proj1 (sound H Hbase)). auto.
  - destruct (IH1 _ _ Hr) as [E Hm]. split; [|exact Hm].
    rewrite E. exact (proj1 (IH2 _ _ Hr)).
  - split.
    + cbn [displayEval]. now rewrite (He ls).
    + apply displaySort_in.
  - discriminate Hc.
  - split.
    + cbn [displayEval]. rewrite (proj1 (IHf _ _ Hr)), (proj1 (IHa _ _ Hr)).
      now rewrite (proj1 (sound Ha Hbase)).
    + rewrite displayEval_inst.
      exact (displayApp_in base test (proj2 (sound Hf Hbase))
        (proj2 (IHf _ _ Hr)) (proj2 (sound Ha Hbase))
        (proj2 (IHa _ _ Hr))).
  - split.
    + cbn [displayEval]. rewrite <- (proj1 (IHA _ _ Hr)).
      rewrite <- (proj1 (sound HA Hbase)).
      apply displayLam_congr. intros x Hx xr Hxr.
      exact (proj1 (IHb _ _ (dv_cons A x xr Hr Hx Hxr))).
    + cbn [displayEval pointEval]. apply (displayLam_in base test (v:=vlevel_eval ls v)).
      * exact (baseLam_in HB Hb Hbase).
      * exact (displayEq_fibre HB IHB Hr).
      * intros x Hx xr Hxr. exact (proj2 (IHb _ _ (dv_cons A x xr Hr Hx Hxr))).
  - split.
    + cbn [displayEval]. rewrite <- (proj1 (IHA _ _ Hr)).
      rewrite <- (proj1 (sound HA Hbase)).
      apply displayPi_congr.
      * intros x Hx. exact (proj1 (sound HB (pv_cons A x Hbase Hx))).
      * intros x Hx xr Hxr. exact (proj1 (IHB _ _ (dv_cons A x xr Hr Hx Hxr))).
    + cbn [pointEval displayEval vlevel_eval].
      assert (Him : forall i j, vlevel_imax_nat i j = imaxNat i j).
      { intros i [|j]; reflexivity. }
      rewrite Him. apply displayPi_in.
      * exact (pointEq_type (sound HA) Hbase).
      * exact (displayEq_type HA IHA Hr).
      * intros x Hx. exact (pointEq_type (sound HB) (pv_cons A x Hbase Hx)).
      * intros x Hx xr Hxr. exact (displayEq_type HB IHB (dv_cons A x xr Hr Hx Hxr)).
  - rewrite <- (proj1 (IHA _ _ Hr)). exact (IHe _ _ Hr).
  - pose proof (proj2 (sound Ha Hbase)) as Hm.
    assert (E : displayEval rho sigma (VApp (VLam A b) a) =
                displayEval rho sigma (vinst0 b a)).
    { rewrite displayEval_inst. apply (displayBeta (b:=fun x xr => displayEval (pointPush x rho) (pointPush xr sigma) b)); [exact Hm|exact (proj2 (IHa _ _ Hr))]. }
    split; [exact E|]. rewrite E.
    assert (E' : val rho (VApp (VLam A b) a) = val rho (vinst0 b a)).
    { rewrite pointEval_inst. exact (app_lamV (fun x => val (pointPush x rho) b) Hm). }
    rewrite E'. exact (proj2 (IHE _ _ Hr)).
  - pose proof (proj2 (sound He Hbase)) as Hm.
    assert (E : displayEval rho sigma (VLam A (VApp (vlift e) (VBVar 0))) =
                displayEval rho sigma e).
    { transitivity (displayLam (val rho A) (displayEval rho sigma A)
                        (displayApp (displayEval rho sigma e))).
      - apply displayLam_congr. intros x _ xr _. cbn [pointEval displayEval pointPush].
        now rewrite displayEval_lift.
      - exact (displayEta base test Hm (proj2 (IHe _ _ Hr)) (displayEq_fibre HB IHB Hr)). }
    split; [exact E|]. rewrite E.
    assert (E' : val rho (VLam A (VApp (vlift e) (VBVar 0))) = val rho e).
    { transitivity (lamV (decode (val rho A)) (fun x => app (val rho e) x)).
      - apply lamV_congr. intros x _. cbn [pointEval pointPush]. f_equal. apply pointEval_lift.
      - rewrite pointEval_pi in Hm.
        exact (lamV_eta Hm (pointEq_fibre (sound HB) Hbase)). }
    rewrite E'. exact (proj2 (IHe _ _ Hr)).
  - pose proof (displayEq_type Hp IHp Hr) as HD. split; [|exact (proj2 (IHh _ _ Hr))].
    pose proof (HD _ (proj2 (sound Hh Hbase))) as H1.
    pose proof (HD _ (proj2 (sound Hh' Hbase))) as H2.
    rewrite (eq_pt_of_mem_univ_zero (proj2 (proj2 (in_pointed H1)) eq_refl)
                                   (proj2 (IHh _ _ Hr))).
    symmetry. exact (eq_pt_of_mem_univ_zero (proj2 (proj2 (in_pointed H2)) eq_refl)
                                           (proj2 (IHh' _ _ Hr))).
  - exact (False_rect _ Hdf).
Qed.

Theorem displayEq_sound {U G e e' A} :
  VCtxWF venv_empty U G -> VIsDefEq venv_empty U G e e' A ->
  displayEq G e e' A.
Proof.
  intros HG He. exact (displayEq_strong (VIsDefEq_strong VEnvWF_empty HG He)).
Qed.

Theorem displayVal_lift {U G rho} : VCtxWF venv_empty U G ->
  pointVal base ls G rho -> exists sigma, displayVal G rho sigma.
Proof.
  intros HG Hr. revert HG. induction Hr as [rho|G A rho x Hr IH Hx]; intro HG.
  - exists (fun _ => pt). constructor.
  - destruct HG as [HG [u HA]]. destruct (IH HG) as [sigma Hs].
    pose proof (VIsDefEq_strong VEnvWF_empty HG HA) as HS.
    pose proof (displayEq_type HS (displayEq_strong HS) Hs _ Hx) as H.
    exists (pointPush (chosen (app (displayEval rho sigma A) x)) sigma).
    apply dv_cons; [exact Hs|exact Hx|exact (proj1 (proj2 (in_pointed H)))].
Qed.
End Lifting.
Print Assumptions displayEq_sound.
Print Assumptions displayVal_lift.
