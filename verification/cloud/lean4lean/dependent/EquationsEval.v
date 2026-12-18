(** Compositional evaluation of LeanPort terms in pointed codes.
    The observer is fixed throughout a derivation. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes.
Import ListNotations.
Set Implicit Arguments.

Section Evaluation.
Context {V : Type} `{ST : SetTheory V}.
Variable observe : V -> V -> Prop.
Variable ls : list nat.

Definition pointPush (x : V) (rho : nat -> V) (i : nat) :=
  match i with 0 => x | S j => rho j end.

Fixpoint pointEval (rho : nat -> V) (e : VExpr) : V :=
  match e with
  | VBVar i => rho i
  | VSort u => sortCode (vlevel_eval ls u)
  | VConst _ _ => pt
  | VApp f a => app (pointEval rho f) (pointEval rho a)
  | VLam A b => lamV (decode (pointEval rho A))
                      (fun x => pointEval (pointPush x rho) b)
  | VForallE A B => piCode observe (pointEval rho A)
                           (fun x => pointEval (pointPush x rho) B)
  end.

Lemma pointEval_liftN e : forall k rho rho',
  (forall i, rho' (vliftVar 1 i k) = rho i) ->
  pointEval rho' (vliftN 1 k e) = pointEval rho e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros k rho rho' Hr; cbn [pointEval vliftN]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (pointPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
  - rewrite (IHA _ _ _ Hr). apply piCode_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (pointPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
Qed.

Lemma pointEval_lift e rho x :
  pointEval (pointPush x rho) (vlift e) = pointEval rho e.
Proof. apply pointEval_liftN. intros i. reflexivity. Qed.

Lemma pointEval_subst e : forall s rho rho',
  (forall i, pointEval rho (s i) = rho' i) ->
  pointEval rho (vsubst s e) = pointEval rho' e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros s rho rho' Hr; cbn [pointEval vsubst]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    cbn [vsubst_lift pointPush]. rewrite pointEval_lift. apply Hr.
  - rewrite (IHA _ _ _ Hr). apply piCode_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    cbn [vsubst_lift pointPush]. rewrite pointEval_lift. apply Hr.
Qed.

Lemma pointEval_inst e a rho :
  pointEval rho (vinst0 e a) =
    pointEval (pointPush (pointEval rho a) rho) e.
Proof.
  rewrite vinst_eq_vsubst. apply pointEval_subst. intros [|i]; reflexivity.
Qed.

Inductive pointVal : list VExpr -> (nat -> V) -> Prop :=
| pv_nil : forall rho, pointVal [] rho
| pv_cons : forall G A rho x, pointVal G rho ->
    x ∈ˢ decode (pointEval rho A) -> pointVal (A :: G) (pointPush x rho).

Lemma pointEval_lookup {G i A} (H : VLookup G i A) :
  forall rho, pointVal G rho -> rho i ∈ˢ decode (pointEval rho A).
Proof.
  induction H; intros rho Hr; inversion Hr; subst;
    rewrite pointEval_lift; cbn [pointPush]; auto.
Qed.

Lemma pointEval_sort rho u : decode (pointEval rho (VSort u)) =
  pointedUniverse (vlevel_eval ls u).
Proof. apply decode_code. Qed.

Lemma pointEval_pi rho A B : decode (pointEval rho (VForallE A B)) =
  piV (decode (pointEval rho A)) (fun x => decode (pointEval (pointPush x rho) B)).
Proof. apply decode_code. Qed.

Definition pointEq G e e' A : Prop :=
  forall rho, pointVal G rho ->
    pointEval rho e = pointEval rho e' /\
    pointEval rho e ∈ˢ decode (pointEval rho A).

Lemma pointEq_type {G A A' u} (H : pointEq G A A' (VSort u))
    {rho} (Hr : pointVal G rho) :
  pointEval rho A ∈ˢ pointedUniverse (vlevel_eval ls u).
Proof.
  rewrite <- (pointEval_sort rho u). exact (proj2 (H rho Hr)).
Qed.

Lemma pointEq_fibre {G A B u} (H : pointEq (A :: G) B B (VSort u))
    {rho} (Hr : pointVal G rho) :
  forall x, x ∈ˢ decode (pointEval rho A) ->
    IsTy (decode (pointEval (pointPush x rho) B)).
Proof.
  intros x Hx. pose proof (pointEq_type H (pv_cons A x Hr Hx)) as Hb.
  exact (IsTy_of_mem_typeU (proj1 (in_pointed Hb))).
Qed.

Theorem pointEq_strong {U G e e' A} :
  VIsDefEqStrong venv_empty U G e e' A -> pointEq G e e' A.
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
    intros rho Hr.
  - split; [reflexivity|]. exact (pointEval_lookup Hlk Hr).
  - destruct (IH rho Hr) as [E Hm]. rewrite <- E. auto.
  - destruct (IH1 rho Hr) as [E1 Hm]. split; [|exact Hm].
    rewrite E1. exact (proj1 (IH2 rho Hr)).
  - split.
    + cbn [pointEval]. now rewrite (He ls).
    + rewrite pointEval_sort. apply sort_in.
  - discriminate Hc.
  - split.
    + cbn [pointEval]. now rewrite (proj1 (IHf rho Hr)), (proj1 (IHa rho Hr)).
    + rewrite pointEval_inst.
      pose proof (proj2 (IHf rho Hr)) as Hm. rewrite pointEval_pi in Hm.
      exact (app_mem_piV Hm (proj2 (IHa rho Hr))).
  - split.
    + cbn [pointEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply lamV_congr. intros x Hx. exact (proj1 (IHb _ (pv_cons A x Hr Hx))).
    + rewrite pointEval_pi. apply lamV_mem.
      * intros x Hx. exact (proj2 (IHb _ (pv_cons A x Hr Hx))).
      * exact (pointEq_fibre IHB Hr).
  - split.
    + cbn [pointEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply piCode_congr. intros x Hx. exact (proj1 (IHB _ (pv_cons A x Hr Hx))).
    + rewrite pointEval_sort. cbn [vlevel_eval].
      assert (Him : forall i j, vlevel_imax_nat i j = imaxNat i j).
      { intros i [|j]; reflexivity. }
      rewrite Him. apply piCode_in.
      * exact (pointEq_type IHA Hr).
      * intros x Hx. exact (pointEq_type IHB (pv_cons A x Hr Hx)).
  - rewrite <- (proj1 (IHA rho Hr)). exact (IHe rho Hr).
  - assert (E : pointEval rho (VApp (VLam A b) a) = pointEval rho (vinst0 b a)).
    { rewrite pointEval_inst.
      exact (app_lamV (fun x => pointEval (pointPush x rho) b) (proj2 (IHa rho Hr))). }
    split; [exact E|]. rewrite E. exact (proj2 (IHE rho Hr)).
  - pose proof (proj2 (IHe rho Hr)) as Hm. rewrite pointEval_pi in Hm.
    assert (E : pointEval rho (VLam A (VApp (vlift e) (VBVar 0))) = pointEval rho e).
    { transitivity (lamV (decode (pointEval rho A)) (fun x => app (pointEval rho e) x)).
      - apply lamV_congr. intros x _. cbn [pointEval pointPush].
        now rewrite pointEval_lift.
      - exact (lamV_eta Hm (pointEq_fibre IHB Hr)). }
    split; [exact E|]. rewrite E. exact (proj2 (IHe rho Hr)).
  - pose proof (proj2 (proj2 (in_pointed (pointEq_type IHp Hr))) eq_refl) as H0.
    split; [|exact (proj2 (IHh rho Hr))].
    rewrite (eq_pt_of_mem_univ_zero H0 (proj2 (IHh rho Hr))).
    symmetry. exact (eq_pt_of_mem_univ_zero H0 (proj2 (IHh' rho Hr))).
  - exact (False_rect _ Hdf).
Qed.

Theorem pointEq_sound {U G e e' A} :
  VCtxWF venv_empty U G -> VIsDefEq venv_empty U G e e' A ->
  pointEq G e e' A.
Proof.
  intros HG He. exact (pointEq_strong (VIsDefEq_strong VEnvWF_empty HG He)).
Qed.

(** No consistency or semantic satisfiability restriction on G. *)
Theorem pointVal_exists {U G} : VCtxWF venv_empty U G -> exists rho, pointVal G rho.
Proof.
  induction G as [|A G IH]; intro HG.
  - exists (fun _ => pt). apply pv_nil.
  - destruct HG as [HG [u HA]]. destruct (IH HG) as [rho Hr].
    pose proof (pointEq_type (pointEq_sound HG HA) Hr) as Hm.
    exists (pointPush (chosen (pointEval rho A)) rho).
    apply pv_cons; [exact Hr|exact (proj1 (proj2 (in_pointed Hm)))].
Qed.

Theorem pointEq_test {U G e e'} (HG : VCtxWF venv_empty U G)
    (H : VIsDefEqU venv_empty U G e e') :
  exists rho, pointVal G rho /\ pointEval rho e = pointEval rho e'.
Proof.
  destruct (pointVal_exists HG) as [rho Hr]. destruct H as [A He].
  exists rho. split; [exact Hr|]. exact (proj1 (pointEq_sound HG He Hr)).
Qed.
End Evaluation.
Print Assumptions pointEq_sound.
Print Assumptions pointVal_exists.
Print Assumptions pointEq_test.
