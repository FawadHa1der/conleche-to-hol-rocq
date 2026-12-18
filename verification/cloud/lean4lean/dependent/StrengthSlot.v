(** Executable representatives. [slot] uses semantic level comparison
    throughout and never branches on a sealed syntactic decision proof. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping InjectivityPreservation.
From Joint Require Import StrengthReps.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint slot (M : list (list VLevel)) (x : list VLevel) : nat :=
  match M with
  | [] => 0
  | a :: D => if levels_match a x then 0 else S (slot D x)
  end.

Lemma slot_first M x :
  slot M x = list_index M (first_instance M x).
Proof.
  induction M as [|a M ih]; cbn; [reflexivity|].
  destruct (levels_match a x) eqn:h.
  - now rewrite ls_eqb_refl.
  - destruct (ls_eqb a (first_instance M x)) eqn:ha; [|now rewrite ih].
    apply ls_eqb_eq in ha. subst a.
    rewrite (proj2 (levels_match_iff _ _) (first_related M x)) in h. discriminate.
Qed.

Theorem slot_ideq {M x} : In x M -> slot M x = ideq M x.
Proof.
  intro h. unfold ideq, ac_idx. rewrite (@uf_rep M x h). apply slot_first.
Qed.

Theorem slot_bound {M x} : In x M -> slot M x < length M.
Proof.
  intro h. rewrite slot_first. exact (proj1 (@list_index_spec _ _ (first_present h))).
Qed.

Print Assumptions slot_ideq.
Print Assumptions slot_bound.
