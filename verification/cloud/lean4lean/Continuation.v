(** A faithful observation formed solely with Π and Prop.
    These are additional types, not replacement equality rules. *)
From Stdlib Require Import List Arith.PeanoNat micromega.Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary.
Import ListNotations.
Set Implicit Arguments.

Definition predicates (a : VExpr) := VForallE a (VSort VLZero).
Definition observe (a b : VExpr) := VForallE a (predicates (predicates b)).

Theorem predicates_typed {env U G a u} :
  VHasType env U G a (VSort u) ->
  VHasType env U G (predicates a) (VSort (VLIMax u (VLSucc VLZero))).
Proof.
  intro H. apply VHasType_forallE; [exact H | apply VHasType_sort; exact I].
Qed.

Theorem observe_typed {env U G a b u v} :
  VHasType env U G a (VSort u) ->
  VHasType env U (a :: G) b (VSort v) ->
  VHasType env U G (observe a b)
    (VSort (VLIMax u (VLIMax (VLIMax v (VLSucc VLZero)) (VLSucc VLZero)))).
Proof.
  intros Ha Hb. apply VHasType_forallE; [exact Ha |].
  now apply predicates_typed, predicates_typed.
Qed.

Section Faithful.
Context {V : Type} `{ST : SetTheory V}.

Definition predSpace (X : V) := piV X (fun _ => typeU 0).
Definition observeSpace (A : V) (B : V -> V) :=
  piV A (fun x => predSpace (predSpace (B x))).

Lemma predicates_read {ls rho a A} :
  Reads ls rho a A -> Reads ls rho (predicates a) (predSpace A).
Proof. intro H. apply read_pi; [exact H |]. intro x. exact (read_sort ls _ VLZero). Qed.

Theorem observe_reads {ls rho a b A} {B : V -> V} :
  Reads ls rho a A ->
  (forall x : V, Reads ls (fun i => match i with 0 => x | S k => rho k end) b (B x)) ->
  Reads ls rho (observe a b) (observeSpace A B).
Proof.
  intros Ha Hb. apply read_pi; [exact Ha |]. intro x.
  apply predicates_read, predicates_read. exact (Hb x).
Qed.

Theorem observe_universe {A : V} {B : V -> V} {u v : nat} :
  A ∈ˢ typeU u -> (forall x, x ∈ˢ A -> B x ∈ˢ typeU v) ->
  observeSpace A B ∈ˢ typeU (Nat.max u (Nat.max v 1)).
Proof.
  intros HA HB.
  replace (Nat.max u (Nat.max v 1)) with (imaxNat u (imaxNat (imaxNat v 1) 1)).
  2: { destruct v; simpl; lia. }
  apply piV_mem_typeU; [exact HA |]. intros x Hx.
  apply piV_mem_typeU; [| intros; apply typeU_mem_typeU_succ].
  apply piV_mem_typeU; [apply HB; exact Hx | intros; apply typeU_mem_typeU_succ].
Qed.

(** Global sections and non-propositional fibres rule out both exceptional
    equalities, unless both domains are empty. *)
Definition Rich (F : V -> V) : Prop :=
  (exists f : V -> V, forall x, f x ∈ˢ F x) /\
  (forall x, ~ (F x ∈ˢ univ 0)).

Lemma rich_unit_domain {A : V} {B : V -> V} :
  Rich B -> piV A B = unitSet -> A = empty.
Proof.
  intros [_ HB] H. apply ext. intro z. split; intro Hz; exfalso.
  - assert (Hp : pt ∈ˢ piV A B) by (rewrite H; exact pt_mem_unitSet).
    assert (Hnp : ~ isPropFibres A B) by (intro Hf; exact (HB z (Hf z Hz))).
    rewrite (piV_false Hnp) in Hp. exact (ne_pt_of_mem_piSet Hp eq_refl).
  - exact (not_mem_empty Hz).
Qed.

Lemma rich_occupied {A : V} {B : V -> V} :
  Rich B -> piV A B <> empty.
Proof.
  intros [[f Hf] _] H.
  assert (Ho : exists z, z ∈ˢ piV A B).
  { destruct (classic_em (isPropFibres A B)) as [Hp | Hp].
    - rewrite (piV_true Hp). exists pt. apply pt_mem_truthVal.
      intros x Hx. exists (f x). apply Hf.
    - rewrite (piV_false Hp). exists (graph f A).
      apply graph_mem_piSet. intros x Hx. apply Hf. }
  destruct Ho as [z Hz]. rewrite H in Hz. exact (not_mem_empty Hz).
Qed.

Lemma rich_reflects {A A' : V} {B B' : V -> V} :
  Rich B -> Rich B' -> piV A B = piV A' B' ->
  A = A' /\ forall x, x ∈ˢ A -> B x = B' x.
Proof.
  intros H H' He.
  destruct (proj1 (product_kernel _ _ _ _) He) as [HH | [[H0 _] | [H1 H1']]].
  - exact HH.
  - exfalso. exact (rich_occupied H H0).
  - pose proof (rich_unit_domain H H1) as HA.
    pose proof (rich_unit_domain H' H1') as HA'. subst A A'.
    split; [reflexivity |]. intros x Hx. exfalso. exact (not_mem_empty Hx).
Qed.

Lemma prop_rich : Rich (fun _ => typeU 0).
Proof.
  split.
  - exists (fun _ => empty). intro x. apply empty_mem_typeU.
  - intro x. exact (irreflexive_mem (univ 0)).
Qed.

Lemma predSpace_injective {X Y : V} : predSpace X = predSpace Y -> X = Y.
Proof. intro H. exact (proj1 (rich_reflects prop_rich prop_rich H)). Qed.

Lemma double_rich (B : V -> V) :
  Rich (fun x => predSpace (predSpace (B x))).
Proof.
  assert (Hnp : forall X : V, ~ isPropFibres (predSpace X) (fun _ => typeU 0)).
  { intros X H.
    apply (rich_occupied (A := X) prop_rich). apply ext. intros z. split; intro Hz; exfalso.
    - exact (irreflexive_mem (univ 0) (H z Hz)).
    - exact (not_mem_empty Hz). }
  assert (Hg : forall X : V,
            graph (fun _ => empty) (predSpace X) ∈ˢ predSpace (predSpace X)).
  { intro X. change (graph (fun _ => empty) (predSpace X) ∈ˢ piV (predSpace X) (fun _ => typeU 0)). rewrite (piV_false (Hnp X)).
    apply graph_mem_piSet. intros x Hx. apply empty_mem_typeU. }
  split.
  - exists (fun x => graph (fun _ => empty) (predSpace (B x))). intro x. apply Hg.
  - intros x H. exact (graph_ne_pt (eq_pt_of_mem_univ_zero H (Hg (B x)))).
Qed.

Theorem observe_exact (A A' : V) (B B' : V -> V) :
  observeSpace A B = observeSpace A' B' <->
  A = A' /\ forall x, x ∈ˢ A -> B x = B' x.
Proof.
  split.
  - intro H. destruct (rich_reflects (double_rich B) (double_rich B') H) as [HA HB].
    split; [exact HA |]. intros x Hx.
    exact (predSpace_injective (predSpace_injective (HB x Hx))).
  - intros [HA HB]. subst A'. apply piV_congr. intros x Hx. now rewrite (HB x Hx).
Qed.

Theorem no_observation_decoder :
  ~ exists recover : V -> V, forall A B, recover (piV A B) = observeSpace A B.
Proof.
  intros [D H]. destruct (domain_loss (Nat.neq_0_succ 0)) as [Hne He].
  apply Hne.
  apply (proj1 (proj1 (observe_exact (typeU 0) (typeU 1)
    (fun _ => empty) (fun _ => empty)) (eq_trans (eq_sym (H _ _))
    (eq_trans (f_equal D He) (H _ _))))).
Qed.

End Faithful.

Print Assumptions predicates_typed.
Print Assumptions observe_typed.
Print Assumptions observe_reads.
Print Assumptions observe_universe.
Print Assumptions observe_exact.
Print Assumptions no_observation_decoder.

(** Zero, one, two applications of X ↦ (X → Prop) to a fibre.
    Failure at depths 0 and 1 has the same witness. *)
Section Depth.
Context {V : Type} `{ST : SetTheory V}.

Lemma pred_empty : predSpace empty = unitSet.
Proof.
  assert (Hp : isPropFibres empty (fun _ => typeU 0)).
  { intros z Hz. exfalso. exact (not_mem_empty Hz). }
  unfold predSpace. rewrite (piV_true Hp). apply ext. intro z.
  unfold piR. rewrite mem_truthVal, mem_unitSet_iff. split.
  - exact (@proj1 _ _).
  - intro H. split; [exact H |].
    intros x Hx. exfalso. exact (not_mem_empty Hx).
Qed.

Lemma single_loses_domain (A : V) :
  piV A (fun _ => predSpace empty) = unitSet.
Proof.
  rewrite pred_empty.
  assert (Hp : isPropFibres A (fun _ => unitSet)).
  { intros z Hz. exact unitSet_mem_univ_zero. }
  rewrite (piV_true Hp). apply ext. intro z.
  unfold piR. rewrite mem_truthVal, mem_unitSet_iff. split.
  - exact (@proj1 _ _).
  - intro H. split; [exact H |].
    intros x Hx. exists pt. exact pt_mem_unitSet.
Qed.

Theorem double_is_first (n m : nat) : n <> m ->
   piV (typeU n) (fun _ => empty) = piV (typeU m) (fun _ => empty) /\
   piV (typeU n) (fun _ => predSpace empty) = piV (typeU m) (fun _ => predSpace empty) /\
   observeSpace (typeU n) (fun _ => empty) <> observeSpace (typeU m) (fun _ => empty).
Proof.
  intro H. destruct (domain_loss H) as [Hne He].
  split; [exact He |]. split; [now rewrite !single_loses_domain |].
  intro Ho. apply Hne. apply observe_exact in Ho. exact (proj1 Ho).
Qed.

End Depth.

Lemma observe_liftN (n k : nat) (A B : VExpr) :
  vliftN n k (observe A B) = observe (vliftN n k A) (vliftN n (S k) B).
Proof. reflexivity. Qed.

Lemma observe_inst (k : nat) (A B t : VExpr) :
  vinst (observe A B) t k = observe (vinst A t k) (vinst B t (S k)).
Proof. reflexivity. Qed.

Lemma observe_instL (us : list VLevel) (A B : VExpr) :
  vinstL us (observe A B) = observe (vinstL us A) (vinstL us B).
Proof. reflexivity. Qed.

Print Assumptions double_is_first.
Print Assumptions observe_liftN.
Print Assumptions observe_inst.
Print Assumptions observe_instL.
