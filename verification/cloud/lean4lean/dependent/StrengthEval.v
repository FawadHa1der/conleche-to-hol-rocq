(** Compositional ranked interpretation. The compatibility arguments
    follow Joint.EquationsEval; the code universe, sorts and product
    operator are now the ranked variants. No inference of a term's type
    or universe from a derivation occurs in the interpreter. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import StrengthRank.
Import ListNotations.
Set Implicit Arguments.

Section Evaluation.
Context {V : Type} `{ST : SetTheory V}.
Variable ls : list nat.

Definition rankPush (x : V) (rho : nat -> V) (i : nat) :=
  match i with 0 => x | S j => rho j end.

Fixpoint rankEval (rho : nat -> V) (e : VExpr) : V :=
  match e with
  | VBVar i => rho i
  | VSort u => rank_sort (vlevel_eval ls u)
  | VConst _ _ => pt
  | VApp f a => app (rankEval rho f) (rankEval rho a)
  | VLam A b => lamV (rank_decode (rankEval rho A))
                      (fun x => rankEval (rankPush x rho) b)
  | VForallE A B => rank_pi (rankEval rho A)
                           (fun x => rankEval (rankPush x rho) B)
  end.

Lemma rankEval_liftN e : forall k rho rho',
  (forall i, rho' (vliftVar 1 i k) = rho i) ->
  rankEval rho' (vliftN 1 k e) = rankEval rho e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros k rho rho' Hr; cbn [rankEval vliftN]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (rankPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
  - rewrite (IHA _ _ _ Hr). apply rank_pi_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (rankPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
Qed.

Lemma rankEval_lift e rho x :
  rankEval (rankPush x rho) (vlift e) = rankEval rho e.
Proof. apply rankEval_liftN. intros i. reflexivity. Qed.

Lemma rankEval_subst e : forall s rho rho',
  (forall i, rankEval rho (s i) = rho' i) ->
  rankEval rho (vsubst s e) = rankEval rho' e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros s rho rho' Hr; cbn [rankEval vsubst]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    cbn [vsubst_lift rankPush]. rewrite rankEval_lift. apply Hr.
  - rewrite (IHA _ _ _ Hr). apply rank_pi_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    cbn [vsubst_lift rankPush]. rewrite rankEval_lift. apply Hr.
Qed.

Lemma rankEval_inst e a rho :
  rankEval rho (vinst0 e a) =
    rankEval (rankPush (rankEval rho a) rho) e.
Proof.
  rewrite vinst_eq_vsubst. apply rankEval_subst. intros [|i]; reflexivity.
Qed.

Inductive rankVal : list VExpr -> (nat -> V) -> Prop :=
| rv_nil : forall rho, rankVal [] rho
| rv_cons : forall G A rho x, rankVal G rho ->
    x ∈ˢ rank_decode (rankEval rho A) -> rankVal (A :: G) (rankPush x rho).

Lemma rankEval_lookup {G i A} (H : VLookup G i A) :
  forall rho, rankVal G rho -> rho i ∈ˢ rank_decode (rankEval rho A).
Proof.
  induction H; intros rho Hr; inversion Hr; subst;
    rewrite rankEval_lift; cbn [rankPush]; auto.
Qed.

Lemma rankEval_sort rho u : rank_decode (rankEval rho (VSort u)) =
  rank_universe (vlevel_eval ls u).
Proof. apply rank_sort_decode. Qed.

Lemma rankEval_pi rho A B : rank_decode (rankEval rho (VForallE A B)) =
  piV (rank_decode (rankEval rho A)) (fun x => rank_decode (rankEval (rankPush x rho) B)).
Proof. apply rank_code_decode. Qed.

Definition rankEq G e e' A : Prop :=
  forall rho, rankVal G rho ->
    rankEval rho e = rankEval rho e' /\
    rankEval rho e ∈ˢ rank_decode (rankEval rho A).

Lemma rankEq_type {G A A' u} (H : rankEq G A A' (VSort u))
    {rho} (Hr : rankVal G rho) :
  rankEval rho A ∈ˢ rank_universe (vlevel_eval ls u).
Proof.
  rewrite <- (rankEval_sort rho u). exact (proj2 (H rho Hr)).
Qed.

Lemma rankEq_fibre {G A B u} (H : rankEq (A :: G) B B (VSort u))
    {rho} (Hr : rankVal G rho) :
  forall x, x ∈ˢ rank_decode (rankEval rho A) ->
    IsTy (rank_decode (rankEval (rankPush x rho) B)).
Proof.
  intros x Hx. pose proof (rankEq_type H (rv_cons A x Hr Hx)) as Hb.
  exact (IsTy_of_mem_typeU (proj1 (in_ranked Hb))).
Qed.

Theorem rankEq_strong {U G e e' A} :
  VIsDefEqStrong venv_empty U G e e' A -> rankEq G e e' A.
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
  - split; [reflexivity|]. exact (rankEval_lookup Hlk Hr).
  - destruct (IH rho Hr) as [E Hm]. rewrite <- E. auto.
  - destruct (IH1 rho Hr) as [E1 Hm]. split; [|exact Hm].
    rewrite E1. exact (proj1 (IH2 rho Hr)).
  - split.
    + cbn [rankEval]. now rewrite (He ls).
    + rewrite rankEval_sort. apply rank_sort_in.
  - discriminate Hc.
  - split.
    + cbn [rankEval]. now rewrite (proj1 (IHf rho Hr)), (proj1 (IHa rho Hr)).
    + rewrite rankEval_inst.
      pose proof (proj2 (IHf rho Hr)) as Hm. rewrite rankEval_pi in Hm.
      exact (app_mem_piV Hm (proj2 (IHa rho Hr))).
  - split.
    + cbn [rankEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply lamV_congr. intros x Hx. exact (proj1 (IHb _ (rv_cons A x Hr Hx))).
    + rewrite rankEval_pi. apply lamV_mem.
      * intros x Hx. exact (proj2 (IHb _ (rv_cons A x Hr Hx))).
      * exact (rankEq_fibre IHB Hr).
  - split.
    + cbn [rankEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply rank_pi_congr. intros x Hx. exact (proj1 (IHB _ (rv_cons A x Hr Hx))).
    + rewrite rankEval_sort. cbn [vlevel_eval].
      assert (Him : forall i j, vlevel_imax_nat i j = imaxNat i j).
      { intros i [|j]; reflexivity. }
      rewrite Him. apply rank_pi_in.
      * exact (rankEq_type IHA Hr).
      * intros x Hx. exact (rankEq_type IHB (rv_cons A x Hr Hx)).
  - rewrite <- (proj1 (IHA rho Hr)). exact (IHe rho Hr).
  - assert (E : rankEval rho (VApp (VLam A b) a) = rankEval rho (vinst0 b a)).
    { rewrite rankEval_inst.
      exact (app_lamV (fun x => rankEval (rankPush x rho) b) (proj2 (IHa rho Hr))). }
    split; [exact E|]. rewrite E. exact (proj2 (IHE rho Hr)).
  - pose proof (proj2 (IHe rho Hr)) as Hm. rewrite rankEval_pi in Hm.
    assert (E : rankEval rho (VLam A (VApp (vlift e) (VBVar 0))) = rankEval rho e).
    { transitivity (lamV (rank_decode (rankEval rho A)) (fun x => app (rankEval rho e) x)).
      - apply lamV_congr. intros x _. cbn [rankEval rankPush].
        now rewrite rankEval_lift.
      - exact (lamV_eta Hm (rankEq_fibre IHB Hr)). }
    split; [exact E|]. rewrite E. exact (proj2 (IHe rho Hr)).
  - pose proof (proj2 (proj2 (in_ranked (rankEq_type IHp Hr))) eq_refl) as H0.
    split; [|exact (proj2 (IHh rho Hr))].
    rewrite (eq_pt_of_mem_univ_zero H0 (proj2 (IHh rho Hr))).
    symmetry. exact (eq_pt_of_mem_univ_zero H0 (proj2 (IHh' rho Hr))).
  - exact (False_rect _ Hdf).
Qed.

Theorem rankEq_sound {U G e e' A} :
  VCtxWF venv_empty U G -> VIsDefEq venv_empty U G e e' A ->
  rankEq G e e' A.
Proof.
  intros HG He. exact (rankEq_strong (VIsDefEq_strong VEnvWF_empty HG He)).
Qed.

(** No consistency or semantic satisfiability restriction on G. *)
Theorem rankVal_exists {U G} : VCtxWF venv_empty U G -> exists rho, rankVal G rho.
Proof.
  induction G as [|A G IH]; intro HG.
  - exists (fun _ => pt). apply rv_nil.
  - destruct HG as [HG [u HA]]. destruct (IH HG) as [rho Hr].
    pose proof (rankEq_type (rankEq_sound HG HA) Hr) as Hm.
    exists (rankPush (rank_chosen (rankEval rho A)) rho).
    apply rv_cons; [exact Hr|exact (proj1 (proj2 (in_ranked Hm)))].
Qed.

Theorem rankEq_test {U G e e'} (HG : VCtxWF venv_empty U G)
    (H : VIsDefEqU venv_empty U G e e') :
  exists rho, rankVal G rho /\ rankEval rho e = rankEval rho e'.
Proof.
  destruct (rankVal_exists HG) as [rho Hr]. destruct H as [A He].
  exists rho. split; [exact Hr|]. exact (proj1 (rankEq_sound HG He Hr)).
Qed.
End Evaluation.
Print Assumptions rankEq_sound.
Print Assumptions rankVal_exists.
Print Assumptions rankEq_test.
