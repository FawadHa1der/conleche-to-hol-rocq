(** What can an extensional model recover about definitional equality?
    Relative to an arbitrary instance of ConLeche.SetTheory. *)
From Stdlib Require Import List Arith.PeanoNat micromega.Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory.
Import ListNotations.
Set Implicit Arguments.

Section Reflection.
Context {V : Type} `{ST : SetTheory V}.

Lemma member_off_point (T : V) :
  T <> empty -> T <> unitSet -> exists f, f ∈ˢ T /\ f <> pt.
Proof.
  intros H0 H1.
  destruct (classic_em (exists f, f ∈ˢ T /\ f <> pt)) as [H | H]; [exact H |].
  exfalso.
  assert (HT : T ∈ˢ univ 0).
  { apply mem_univ_zero. intros z Hz.
    destruct (classic_em (z = pt)) as [He | He]; [exact He |].
    exfalso. apply H. exists z. split; assumption. }
  destruct (classic_em (exists z, z ∈ˢ T)) as [[z Hz] | Hnone].
  - apply H1. exact (eq_unitSet_of_mem_univ_zero HT Hz).
  - apply H0. apply ext. intros z. split; intro Hz; exfalso.
    + apply Hnone. exists z. exact Hz.
    + exact (not_mem_empty Hz).
Qed.

(** A single section can be patched at x by any y in the fibre.
    There is no assumption of a global choice operator. *)
Lemma patch_section {A f x y : V} {B C : V -> V} :
  f ∈ˢ piSet A B -> piSet A B = piSet A C ->
  x ∈ˢ A -> y ∈ˢ B x -> y ∈ˢ C x.
Proof.
  intros Hf Heq Hx Hy.
  set (F := fun t : V => iteV (t = x) y (app f t)).
  assert (Hg : graph F A ∈ˢ piSet A B).
  { apply graph_mem_piSet. intros t Ht. unfold F.
    destruct (classic_em (t = x)) as [He | He].
    - rewrite (iteV_true _ _ He). now subst t.
    - rewrite (iteV_false _ _ He). exact (app_mem_piSet Hf Ht). }
  rewrite Heq in Hg. pose proof (app_mem_piSet Hg Hx) as H.
  rewrite (app_graph (F := F) Hx) in H. unfold F in H.
  rewrite (iteV_true _ _ (eq_refl x)) in H. exact H.
Qed.

Lemma section_exposes_graph {A f : V} {B : V -> V} :
  f ∈ˢ piV A B -> f <> pt -> piV A B = piSet A B.
Proof.
  intros Hf Hne.
  destruct (classic_em (isPropFibres A B)) as [Hp | Hp].
  - rewrite (piV_true Hp) in Hf.
    exfalso. apply Hne. exact (eq_pt_of_mem_piR_true Hf).
  - exact (piV_false Hp).
Qed.

(** Exact classification, including families over an empty domain. *)
Theorem product_kernel (A A' : V) (B B' : V -> V) :
  piV A B = piV A' B' <->
    (A = A' /\ forall x, x ∈ˢ A -> B x = B' x) \/
    (piV A B = empty /\ piV A' B' = empty) \/
    (piV A B = unitSet /\ piV A' B' = unitSet).
Proof.
  split.
  - intro Heq.
    destruct (classic_em (piV A B = empty)) as [H0 | H0].
    { right. left. split; [exact H0 | now rewrite <- Heq]. }
    destruct (classic_em (piV A B = unitSet)) as [H1 | H1].
    { right. right. split; [exact H1 | now rewrite <- Heq]. }
    left.
    destruct (member_off_point H0 H1) as [f [Hf Hne]].
    assert (Hf' : f ∈ˢ piV A' B') by (rewrite <- Heq; exact Hf).
    rewrite (section_exposes_graph Hf Hne),
            (section_exposes_graph Hf' Hne) in Heq.
    pose proof (mem_piSet_of_mem_piV Hf Hne) as Hg.
    pose proof (mem_piSet_of_mem_piV Hf' Hne) as Hg'.
    pose proof (piSet_dom_unique Hg Hg') as HA. subst A'.
    split; [reflexivity |]. intros x Hx. apply ext. intro y. split.
    + exact (patch_section Hg Heq Hx).
    + exact (patch_section Hg' (eq_sym Heq) Hx).
  - intros [[HA HB] | [[H0 H0'] | [H1 H1']]].
    + subst A'. exact (piV_congr HB).
    + now rewrite H0, H0'.
    + now rewrite H1, H1'.
Qed.

Lemma irreflexive_mem (x : V) : ~ (x ∈ˢ x).
Proof.
  intro Hx.
  assert (Hs : x ∈ˢ upair x x) by (apply mem_upair; now left).
  destruct (regularity (upair x x) (ex_intro _ x Hs)) as [y [Hy H]].
  apply mem_upair in Hy. assert (y = x) by tauto. subst y.
  apply H. exists x. split; assumption.
Qed.

Lemma lower_sort_member {n m : nat} :
  n < m -> typeU n ∈ˢ typeU m.
Proof.
  intro H. apply mem_typeU_pos; [lia |]. split.
  - apply (univ_mono (m := S n)); [lia |].
    exact (mem_univ_of_mem_typeU (typeU_mem_typeU_succ n)).
  - apply IsTy_typeU.
Qed.

Theorem typeU_injective (n m : nat) : typeU n = typeU m -> n = m.
Proof.
  intro Heq. destruct (Nat.lt_trichotomy n m) as [H | [H | H]].
  - exfalso. apply (irreflexive_mem (typeU n)).
    pose proof (lower_sort_member H) as Hm. now rewrite <- Heq in Hm.
  - exact H.
  - exfalso. apply (irreflexive_mem (typeU m)).
    pose proof (lower_sort_member H) as Hm. now rewrite Heq in Hm.
Qed.

Theorem sort_reflection (u v : VLevel) :
  (forall ls, typeU (vlevel_eval ls u) = typeU (vlevel_eval ls v)) <->
  vlevel_equiv u v.
Proof.
  split; intros H ls.
  - apply typeU_injective. apply H.
  - now rewrite (H ls).
Qed.

(** Positive bridge for domains which are themselves sorts. *)
Theorem sort_domain_reflection (env : VEnv) (U : nat) (G : list VExpr)
    (u v : VLevel) (B C : list nat -> V -> V) :
  vlevel_wf U u -> vlevel_wf U v ->
  (forall ls, piV (typeU (vlevel_eval ls u)) (B ls) =
              piV (typeU (vlevel_eval ls v)) (C ls)) ->
  (forall ls, piV (typeU (vlevel_eval ls u)) (B ls) <> empty) ->
  (forall ls, piV (typeU (vlevel_eval ls u)) (B ls) <> unitSet) ->
  VIsDefEq env U G (VSort u) (VSort v) (VSort (VLSucc u)).
Proof.
  intros Hu Hv H H0 H1. apply VDF_sortDF; [exact Hu | exact Hv |].
  apply (proj1 (sort_reflection u v)). intro ls.
  destruct (proj1 (product_kernel _ _ _ _) (H ls))
    as [[He _] | [[He _] | [He _]]].
  - exact He.
  - exfalso. exact (H0 ls He).
  - exfalso. exact (H1 ls He).
Qed.

(** The following three clauses are the entire denotation relation used
    here. No claim is made about terms outside this fragment. *)
Inductive Reads (ls : list nat) : (nat -> V) -> VExpr -> V -> Prop :=
| read_var : forall rho i, Reads ls rho (VBVar i) (rho i)
| read_sort : forall rho u, Reads ls rho (VSort u) (typeU (vlevel_eval ls u))
| read_pi : forall rho a b A B,
    Reads ls rho a A ->
    (forall x : V, Reads ls (fun i => match i with 0 => x | S k => rho k end) b (B x)) ->
    Reads ls rho (VForallE a b) (piV A B).

Fixpoint numeral_level (n : nat) : VLevel :=
  match n with 0 => VLZero | S k => VLSucc (numeral_level k) end.

Lemma numeral_value (ls : list nat) (n : nat) :
  vlevel_eval ls (numeral_level n) = n.
Proof. induction n; simpl; congruence. Qed.

Definition bottom_term := VForallE (VSort VLZero) (VBVar 0).
Definition family (n : nat) := VForallE (VSort (numeral_level n)) bottom_term.

Lemma family_typed (n : nat) :
  VHasType venv_empty 0 [] (family n) (VSort VLZero).
Proof.
  assert (Hn : vlevel_wf 0 (numeral_level n)) by (induction n; simpl; auto).
  set (w := VLIMax (VLSucc (numeral_level n)) (VLIMax (VLSucc VLZero) VLZero)).
  unfold VHasType. eapply VDF_defeqDF with (A := VSort w) (u := VLSucc w).
  - apply VDF_sortDF.
    + unfold w. simpl. tauto.
    + exact I.
    + intro ls. reflexivity.
  - unfold w, family, bottom_term. apply VHasType_forallE.
    + apply VHasType_sort. exact Hn.
    + apply VHasType_forallE.
      * apply VHasType_sort. exact I.
      * apply VHasType_bvar. exact (VLookupZero (VSort VLZero) [VSort (numeral_level n)]).
Qed.

Lemma empty_fibre {A x : V} {B : V -> V} :
  x ∈ˢ A -> B x = empty -> piV A B = empty.
Proof.
  intros Hx He. apply ext. intros z. split; intro Hz; exfalso.
  - pose proof (app_mem_piV Hz Hx) as H. rewrite He in H. exact (not_mem_empty H).
  - exact (not_mem_empty Hz).
Qed.

Theorem family_collapses (n : nat) (ls : list nat) (rho : nat -> V) :
  Reads ls rho (family n) empty.
Proof.
  assert (H0 : piV (typeU 0) (fun x => x) = empty).
  { eapply empty_fibre; [apply empty_mem_typeU | reflexivity]. }
  assert (Hn : piV (typeU (vlevel_eval ls (numeral_level n))) (fun _ => empty) = empty).
  { eapply empty_fibre; [apply empty_mem_typeU | reflexivity]. }
  rewrite <- Hn. apply read_pi; [apply read_sort |]. intro x.
  rewrite <- H0. apply read_pi; [exact (read_sort ls _ VLZero) |]. intro y.
  change (Reads ls (fun i => match i with 0 => y | 1 => x | S (S k) => rho k end)
                  (VBVar 0) y).
  exact (read_var ls (fun i => match i with 0 => y | 1 => x | S (S k) => rho k end) 0).
Qed.

(** Unconditional failure of domain recovery from product values.
    The domains are themselves distinct sets in every SetTheory instance. *)
Theorem domain_loss (n m : nat) : n <> m ->
    typeU n <> typeU m /\
    piV (typeU n) (fun _ => empty) = piV (typeU m) (fun _ => empty).
Proof.
  intro H. split.
  - intro He. apply H. exact (typeU_injective n m He).
  - transitivity empty.
    + eapply empty_fibre; [apply empty_mem_typeU | reflexivity].
    + symmetry. eapply empty_fibre; [apply empty_mem_typeU | reflexivity].
Qed.

End Reflection.

(** Only this syntactic corollary is conditional on inversion.
    These two premises are specializations of LeanPort.PatternConfluence
    VIsDefEqU_sort_inv and the first conclusion of VIsDefEqU_forallE_inv. *)
Theorem family_separated
    (sort_inv : forall u v, VIsDefEqU venv_empty 0 [] (VSort u) (VSort v) ->
                            vlevel_equiv u v)
    (pi_inv : forall a b c d,
      VIsDefEqU venv_empty 0 [] (VForallE a b) (VForallE c d) ->
      VIsDefEqU venv_empty 0 [] a c)
    (n m : nat) :
  VIsDefEqU venv_empty 0 [] (family n) (family m) -> n = m.
Proof.
  intro He. unfold family in He.
  pose proof (sort_inv _ _ (pi_inv _ _ _ _ He) []) as H.
  now rewrite !numeral_value in H.
Qed.

Print Assumptions product_kernel.
Print Assumptions sort_reflection.
Print Assumptions sort_domain_reflection.
Print Assumptions family_typed.
Print Assumptions family_collapses.
Print Assumptions domain_loss.
Print Assumptions family_separated.

Section Determinism.
Context {V : Type} `{ST : SetTheory V}.

Theorem reads_unique (ls : list nat) (rho : nat -> V) (e : VExpr) (w w' : V) :
  Reads ls rho e w -> Reads ls rho e w' -> w = w'.
Proof.
  intros H. revert w'. induction H as [rho i | rho u | rho a b A B Ha IH Ha' IH'];
    intros w' H'; inversion H'; subst; try reflexivity.
  match goal with
  | H0 : Reads _ _ a ?A' |- piV A _ = piV ?A' _ =>
      rewrite (IH A' H0)
  end.
  apply piV_congr. intros x _. eapply IH'. eauto.
Qed.

End Determinism.

Print Assumptions reads_unique.
