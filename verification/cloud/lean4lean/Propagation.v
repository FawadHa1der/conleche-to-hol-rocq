(** How deep can an erased product domain be buried?
    Every additional wrapper has an inhabited non-propositional value. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary.
Import ListNotations.
Set Implicit Arguments.

Definition tower_base (n : nat) := VForallE (family n) bottom_term.
Fixpoint tower (k n : nat) : VExpr :=
  match k with
  | 0 => tower_base n
  | S d => VForallE (tower d n) (VSort VLZero)
  end.

Lemma bottom_typed (G : list VExpr) :
  VHasType venv_empty 0 G bottom_term (VSort VLZero).
Proof.
  unfold VHasType.
  eapply VDF_defeqDF with (A := VSort (VLIMax (VLSucc VLZero) VLZero))
                        (u := VLSucc (VLIMax (VLSucc VLZero) VLZero)).
  - apply VDF_sortDF; [simpl; auto | exact I | intro ls; reflexivity].
  - apply VHasType_forallE; [apply VHasType_sort; exact I |].
    apply VHasType_bvar. exact (VLookupZero (VSort VLZero) G).
Qed.

Definition tower_level (k : nat) :=
  match k with 0 => VLZero | S _ => VLSucc VLZero end.

Theorem tower_typed (k n : nat) :
  VHasType venv_empty 0 [] (tower k n) (VSort (tower_level k)).
Proof.
  induction k as [| k IH].
  - unfold VHasType.
    eapply VDF_defeqDF with (A := VSort (VLIMax VLZero VLZero))
                          (u := VLSucc (VLIMax VLZero VLZero)).
    + apply VDF_sortDF; [simpl; auto | exact I | intro ls; reflexivity].
    + apply VHasType_forallE; [apply family_typed | apply bottom_typed].
  - unfold VHasType.
    set (w := VLIMax (tower_level k) (VLSucc VLZero)).
    eapply VDF_defeqDF with (A := VSort w) (u := VLSucc w).
    + apply VDF_sortDF; [unfold w; destruct k; simpl; auto | exact I |].
      intro ls. unfold w. destruct k; reflexivity.
    + unfold w. apply VHasType_forallE; [exact IH | apply VHasType_sort; exact I].
Qed.

Theorem tower_successor_inhabited (k n : nat) :
  VHasType venv_empty 0 [] (VLam (tower k n) bottom_term) (tower (S k) n).
Proof.
  eapply VHasType_lam; [apply tower_typed | apply bottom_typed].
Qed.

Theorem tower_separated
    (sort_inv : forall u v, VIsDefEqU venv_empty 0 [] (VSort u) (VSort v) ->
                            vlevel_equiv u v)
    (pi_inv : forall a b c d,
      VIsDefEqU venv_empty 0 [] (VForallE a b) (VForallE c d) ->
      VIsDefEqU venv_empty 0 [] a c)
    (k n m : nat) :
  VIsDefEqU venv_empty 0 [] (tower k n) (tower k m) -> n = m.
Proof.
  induction k as [| k IH]; intro H.
  - eapply (family_separated sort_inv pi_inv). exact (pi_inv _ _ _ _ H).
  - apply IH. exact (pi_inv _ _ _ _ H).
Qed.

Section Value.
Context {V : Type} `{ST : SetTheory V}.

Lemma bottom_value (ls : list nat) (rho : nat -> V) :
  Reads ls rho bottom_term empty.
Proof.
  assert (He : piV (typeU 0) (fun x => x) = empty).
  { eapply empty_fibre; [apply empty_mem_typeU | reflexivity]. }
  rewrite <- He. apply read_pi; [exact (read_sort ls _ VLZero) |]. intro x.
  exact (read_var ls (fun i => match i with 0 => x | S k => rho k end) 0).
Qed.

Lemma vacuous_value : piV empty (fun _ => empty) = unitSet.
Proof.
  assert (Hp : isPropFibres empty (fun _ => empty)).
  { intros x Hx. apply empty_mem_univ. }
  rewrite (piV_true Hp). apply ext. intro z.
  unfold piR. rewrite mem_truthVal, mem_unitSet_iff. split.
  - exact (@proj1 _ _).
  - intro H. split; [exact H |].
    intros x Hx. exfalso. exact (not_mem_empty Hx).
Qed.

Fixpoint tower_value (k : nat) : V :=
  match k with
  | 0 => unitSet
  | S d => piV (tower_value d) (fun _ => typeU 0)
  end.

Theorem tower_reads (k n : nat) (ls : list nat) (rho : nat -> V) :
  Reads ls rho (tower k n) (tower_value k).
Proof.
  revert rho. induction k as [| k IH]; intro rho; simpl.
  - rewrite <- vacuous_value. apply read_pi; [apply family_collapses |].
    intro x. apply bottom_value.
  - apply read_pi; [apply IH |]. intro x. exact (read_sort ls _ VLZero).
Qed.

Lemma typeU_zero_above_zero : ~ (typeU 0 ∈ˢ univ 0).
Proof. exact (irreflexive_mem (univ 0)). Qed.

Lemma tower_occupied (k : nat) : exists z : V, z ∈ˢ tower_value k.
Proof.
  induction k as [| k [z Hz]].
  - exists pt. exact pt_mem_unitSet.
  - exists (graph (fun _ => empty) (tower_value k)).
    assert (H : ~ isPropFibres (tower_value k) (fun _ => typeU 0)).
    { intro H. apply typeU_zero_above_zero. exact (H z Hz). }
    cbn [tower_value]. rewrite (piV_false H). apply graph_mem_piSet.
    intros x Hx. apply empty_mem_typeU.
Qed.

Theorem tower_successor_strict (k : nat) :
  Strict (tower_value (S k)) /\
  tower_value (S k) <> empty /\ tower_value (S k) <> unitSet.
Proof.
  destruct (tower_occupied k) as [z Hz].
  assert (H : ~ isPropFibres (tower_value k) (fun _ => typeU 0)).
  { intro H. apply typeU_zero_above_zero. exact (H z Hz). }
  assert (Hs : Strict (tower_value (S k))).
  { cbn [tower_value]. rewrite (piV_false H). apply strict_piSet. }
  split; [exact Hs |]. split.
  - destruct (tower_occupied (S k)) as [w Hw].
    intro He. rewrite He in Hw. exact (not_mem_empty Hw).
  - intro He. apply (proj2 Hs). rewrite He. exact pt_mem_unitSet.
Qed.

End Value.

Print Assumptions tower_typed.
Print Assumptions tower_successor_inhabited.
Print Assumptions tower_reads.
Print Assumptions tower_successor_strict.
Print Assumptions tower_separated.
(** Unlike tower_separated this statement is unconditional.
    A common pure-beta parallel reduct is weaker in scope than VIsDefEqU. *)
Theorem tower_beta_separated (k n m : nat) :
  (exists t, VParRedStar (tower k n) t /\ VParRedStar (tower k m) t) ->
  n = m.
Proof.
  induction k as [| k IH]; intro H.
  - change (exists t, VParRedStar (tower_base n) t /\ VParRedStar (tower_base m) t) in H.
    unfold tower_base, family in H.
    destruct (VParRedStar_forallE_injective H) as [Hf _].
    destruct (VParRedStar_forallE_injective Hf) as [[t [Hn Hm]] _].
    apply VParRedStar_sort_inv in Hn. apply VParRedStar_sort_inv in Hm.
    assert (He : numeral_level n = numeral_level m) by congruence.
    rewrite <- (numeral_value [] n), <- (numeral_value [] m), He. reflexivity.
  - simpl in H. apply IH. exact (proj1 (VParRedStar_forallE_injective H)).
Qed.

Print Assumptions tower_beta_separated.
