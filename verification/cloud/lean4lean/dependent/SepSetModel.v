(** Set-valued evaluation of the full empty-environment calculus.
    The interpretation uses con-leche's [typeU], [piV], [lamV], [app].
    Valid valuations need not exist in inconsistent open contexts. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary Propagation.
Import ListNotations.
Set Implicit Arguments.

Section Evaluation.
Context {V : Type} `{ST : SetTheory V}.
Variable ls : list nat.

Definition modelPush (x : V) (rho : nat -> V) (i : nat) :=
  match i with 0 => x | S j => rho j end.

Fixpoint modelEval (rho : nat -> V) (e : VExpr) : V :=
  match e with
  | VBVar i => rho i
  | VSort u => typeU (vlevel_eval ls u)
  | VConst _ _ => pt
  | VApp f a => app (modelEval rho f) (modelEval rho a)
  | VLam A b => lamV (modelEval rho A)
                    (fun x => modelEval (modelPush x rho) b)
  | VForallE A B => piV (modelEval rho A)
                         (fun x => modelEval (modelPush x rho) B)
  end.

Lemma modelEval_liftN e : forall k rho rho',
  (forall i, rho' (vliftVar 1 i k) = rho i) ->
  modelEval rho' (vliftN 1 k e) = modelEval rho e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros k rho rho' Hr; cbn [modelEval vliftN]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (modelPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
  - rewrite (IHA _ _ _ Hr). apply piV_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (modelPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
Qed.

Lemma modelEval_lift e rho x :
  modelEval (modelPush x rho) (vlift e) = modelEval rho e.
Proof. apply modelEval_liftN. intros i. reflexivity. Qed.

Lemma modelEval_subst e : forall s rho rho',
  (forall i, modelEval rho (s i) = rho' i) ->
  modelEval rho (vsubst s e) = modelEval rho' e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros s rho rho' Hr; cbn [modelEval vsubst]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    cbn [vsubst_lift modelPush]. rewrite modelEval_lift. apply Hr.
  - rewrite (IHA _ _ _ Hr). apply piV_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    cbn [vsubst_lift modelPush]. rewrite modelEval_lift. apply Hr.
Qed.

Lemma modelEval_inst e a rho :
  modelEval rho (vinst0 e a) =
    modelEval (modelPush (modelEval rho a) rho) e.
Proof.
  rewrite vinst_eq_vsubst. apply modelEval_subst. intros [|i]; reflexivity.
Qed.

Inductive modelVal : list VExpr -> (nat -> V) -> Prop :=
| mv_nil : forall rho, modelVal [] rho
| mv_cons : forall G A rho x, modelVal G rho ->
    x ∈ˢ modelEval rho A -> modelVal (A :: G) (modelPush x rho).

Lemma modelEval_lookup {G i A} (H : VLookup G i A) :
  forall rho, modelVal G rho -> rho i ∈ˢ modelEval rho A.
Proof.
  induction H; intros rho Hr; inversion Hr; subst;
    rewrite modelEval_lift; cbn [modelPush]; auto.
Qed.

Lemma modelEval_sort rho u : (modelEval rho (VSort u)) =
  typeU (vlevel_eval ls u).
Proof. reflexivity. Qed.

Lemma modelEval_pi rho A B : (modelEval rho (VForallE A B)) =
  piV (modelEval rho A) (fun x => (modelEval (modelPush x rho) B)).
Proof. reflexivity. Qed.

Definition modelEq G e e' A : Prop :=
  forall rho, modelVal G rho ->
    modelEval rho e = modelEval rho e' /\
    modelEval rho e ∈ˢ modelEval rho A.

Lemma modelEq_type {G A A' u} (H : modelEq G A A' (VSort u))
    {rho} (Hr : modelVal G rho) :
  modelEval rho A ∈ˢ typeU (vlevel_eval ls u).
Proof.
  rewrite <- (modelEval_sort rho u). exact (proj2 (H rho Hr)).
Qed.

Lemma modelEq_fibre {G A B u} (H : modelEq (A :: G) B B (VSort u))
    {rho} (Hr : modelVal G rho) :
  forall x, x ∈ˢ modelEval rho A ->
    IsTy (modelEval (modelPush x rho) B).
Proof.
  intros x Hx. pose proof (modelEq_type H (mv_cons A x Hr Hx)) as Hb.
  exact (IsTy_of_mem_typeU Hb).
Qed.

Theorem modelEq_strong {U G e e' A} :
  VIsDefEqStrong venv_empty U G e e' A -> modelEq G e e' A.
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
  - split; [reflexivity|]. exact (modelEval_lookup Hlk Hr).
  - destruct (IH rho Hr) as [E Hm]. rewrite <- E. auto.
  - destruct (IH1 rho Hr) as [E1 Hm]. split; [|exact Hm].
    rewrite E1. exact (proj1 (IH2 rho Hr)).
  - split.
    + cbn [modelEval]. now rewrite (He ls).
    + rewrite modelEval_sort. apply typeU_mem_typeU_succ.
  - discriminate Hc.
  - split.
    + cbn [modelEval]. now rewrite (proj1 (IHf rho Hr)), (proj1 (IHa rho Hr)).
    + rewrite modelEval_inst.
      pose proof (proj2 (IHf rho Hr)) as Hm. rewrite modelEval_pi in Hm.
      exact (app_mem_piV Hm (proj2 (IHa rho Hr))).
  - split.
    + cbn [modelEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply lamV_congr. intros x Hx. exact (proj1 (IHb _ (mv_cons A x Hr Hx))).
    + rewrite modelEval_pi. apply lamV_mem.
      * intros x Hx. exact (proj2 (IHb _ (mv_cons A x Hr Hx))).
      * exact (modelEq_fibre IHB Hr).
  - split.
    + cbn [modelEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply piV_congr. intros x Hx. exact (proj1 (IHB _ (mv_cons A x Hr Hx))).
    + rewrite modelEval_sort. cbn [vlevel_eval].
      assert (Him : forall i j, vlevel_imax_nat i j = imaxNat i j).
      { intros i [|j]; reflexivity. }
      rewrite Him. apply piV_mem_typeU.
      * exact (modelEq_type IHA Hr).
      * intros x Hx. exact (modelEq_type IHB (mv_cons A x Hr Hx)).
  - rewrite <- (proj1 (IHA rho Hr)). exact (IHe rho Hr).
  - assert (E : modelEval rho (VApp (VLam A b) a) = modelEval rho (vinst0 b a)).
    { rewrite modelEval_inst.
      exact (app_lamV (fun x => modelEval (modelPush x rho) b) (proj2 (IHa rho Hr))). }
    split; [exact E|]. rewrite E. exact (proj2 (IHE rho Hr)).
  - pose proof (proj2 (IHe rho Hr)) as Hm. rewrite modelEval_pi in Hm.
    assert (E : modelEval rho (VLam A (VApp (vlift e) (VBVar 0))) = modelEval rho e).
    { transitivity (lamV (modelEval rho A) (fun x => app (modelEval rho e) x)).
      - apply lamV_congr. intros x _. cbn [modelEval modelPush].
        now rewrite modelEval_lift.
      - exact (lamV_eta Hm (modelEq_fibre IHB Hr)). }
    split; [exact E|]. rewrite E. exact (proj2 (IHe rho Hr)).
  - pose proof (mem_univ_of_mem_typeU (modelEq_type IHp Hr)) as H0.
    split; [|exact (proj2 (IHh rho Hr))].
    rewrite (eq_pt_of_mem_univ_zero H0 (proj2 (IHh rho Hr))).
    symmetry. exact (eq_pt_of_mem_univ_zero H0 (proj2 (IHh' rho Hr))).
  - exact (False_rect _ Hdf).
Qed.

Theorem modelEq_sound {U G e e' A} :
  VCtxWF venv_empty U G -> VIsDefEq venv_empty U G e e' A ->
  modelEq G e e' A.
Proof.
  intros HG He. exact (modelEq_strong (VIsDefEq_strong VEnvWF_empty HG He)).
Qed.


Lemma model_reads {rho e v} : Reads ls rho e v -> modelEval rho e = v.
Proof.
  intros H. induction H; cbn [modelEval]; try reflexivity.
  rewrite IHReads. apply piV_congr. intros x _. apply H1.
Qed.

Theorem model_excludes {U G e A} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G e A ->
  forall rho, modelVal G rho -> modelEval rho A <> empty.
Proof.
  intros wg h rho E K. pose proof (proj2 (modelEq_sound wg h E)) as m.
  rewrite K in m; exact (not_mem_empty m).
Qed.

End Evaluation.

Print Assumptions modelEq_sound.
Print Assumptions model_reads.
Print Assumptions model_excludes.
