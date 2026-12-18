(** Closed observations of an open dependent type.

    Sealing T under Γ produces the closed proposition Π Γ, Π _:T, ⊥.
    The list recursion abstracts the newest variable first. In particular,
    no specialization of a dependent domain to a closed inhabitant occurs.
    All antecedent equalities of the three tests use [] and literal Sort 0.
    Sort tests also need only universe-closed numerals.
    Product cancellation still returns judgmental equalities in the
    original dependent telescope, with one common polymorphic derivation. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint strat_abstract (G : list VExpr) (T : VExpr) : VExpr :=
  match G with
  | [] => T
  | A :: G' => strat_abstract G' (VForallE A T)
  end.

Definition strat_seal G T := strat_abstract G (strat_probe T).

Definition SealedEq E U G T T' :=
  VIsDefEq E U [] (strat_seal G T) (strat_seal G T') (VSort VLZero).

Lemma strat_abstract_prop E U G T T' :
  VEnvWF E -> VCtxWF E U G ->
  VIsDefEq E U G T T' (VSort VLZero) ->
  VIsDefEq E U [] (strat_abstract G T) (strat_abstract G T') (VSort VLZero).
Proof.
  intros wf. revert T T'. induction G as [|A G ih]; intros T T' wg h.
  - exact h.
  - destruct wg as [wg [u ha]].
    apply ih; [exact wg |].
    eapply VDF_defeqDF with (A := VSort (VLIMax u VLZero)).
    + apply VDF_sortDF; [split; [exact (VIsDefEq_sort_r wf wg ha) |exact I]
                      |exact I |intro; reflexivity].
    + exact (VDF_forallEDF ha h).
Qed.

Theorem strat_seal_eq E U G T T' :
  VEnvWF E -> VCtxWF E U G -> SortedEq E U G T T' -> SealedEq E U G T T'.
Proof.
  intros wf wg h. exact (strat_abstract_prop wf wg (strat_probe_map wf wg h)).
Qed.

(** Opening a sealed equation also reconstructs the telescope validity.
    The closed tests do not require separate context premises. *)
Lemma strat_open E U G T T' :
  VEnvWF E -> SortedPiCancellation E ->
  SortedEq E U [] (strat_abstract G T) (strat_abstract G T') ->
  VCtxWF E U G /\ SortedEq E U G T T'.
Proof.
  intros wf pi. revert T T'. induction G as [|A G ih]; intros T T' h.
  - exact (conj I h).
  - destruct (ih _ _ h) as [wg eq].
    destruct (pi _ _ _ _ _ _ wg eq) as [[u ha] hb].
    exact (conj (strat_cons wg ha) hb).
Qed.

Theorem strat_unseal_eq E U G T T' :
  VEnvWF E -> SortedPiCancellation E -> SealedEq E U G T T' ->
  VCtxWF E U G /\ SortedEq E U G T T'.
Proof.
  intros wf pi h.
  destruct (@strat_open E U G (strat_probe T) (strat_probe T') wf pi
              (ex_intro _ VLZero h)) as [wg eq].
  exact (conj wg (proj1 (pi _ _ _ _ _ _ wg eq))).
Qed.

Fixpoint strat_numeral (n : nat) : VLevel :=
  match n with 0 => VLZero | S k => VLSucc (strat_numeral k) end.

Lemma strat_numeral_wf n : vlevel_wf 0 (strat_numeral n).
Proof. induction n; [exact I |exact IHn]. Qed.

Lemma strat_numeral_eval n ls : vlevel_eval ls (strat_numeral n) = n.
Proof. induction n; [reflexivity |now simpl; f_equal]. Qed.

Lemma strat_subst_wf ls : Forall (vlevel_wf 0) (map strat_numeral ls).
Proof. induction ls; constructor; [apply strat_numeral_wf |assumption]. Qed.

Lemma strat_subst_eval ls u :
  vlevel_equiv (vlevel_inst (map strat_numeral ls) u) (strat_numeral (vlevel_eval ls u)).
Proof.
  intros ns. rewrite vlevel_inst_eval, strat_numeral_eval.
  assert (map (vlevel_eval ns) (map strat_numeral ls) = ls) as ->.
  { induction ls as [|x xs ih]; [reflexivity |].
    cbn [map]. now rewrite strat_numeral_eval, ih. }
  reflexivity.
Qed.

Lemma strat_subst_ctx E U G ls :
  VCtxWF E U G -> VCtxWF E 0 (map (vinstL (map strat_numeral ls)) G).
Proof.
  induction G as [|A G ih]; [intros; exact I |].
  intros [wg ha]. split; [exact (ih wg) |exact (VIsType_instL (strat_subst_wf ls) ha)].
Qed.

Lemma strat_subst_sort E G ls u :
  SortedEq E 0 G
    (VSort (vlevel_inst (map strat_numeral ls) u)) (VSort (strat_numeral (vlevel_eval ls u))).
Proof.
  eexists. apply VDF_sortDF.
  - exact (vlevel_inst_wf_any u (strat_subst_wf ls)).
  - apply strat_numeral_wf.
  - apply strat_subst_eval.
Qed.

Definition ClosedSortTest E :=
  forall G n m, SealedEq E 0 G (VSort (strat_numeral n)) (VSort (strat_numeral m)) -> n = m.

Definition ClosedHeadTest E :=
  forall G n A B, ~ SealedEq E 0 G (VSort (strat_numeral n)) (VForallE A B).

Definition ClosedPiTest E :=
  forall U G A B A' B', SealedEq E U G (VForallE A B) (VForallE A' B') ->
    SortedEq E U G A A' /\ SortedEq E U (A :: G) B B'.

Lemma strat_test_sorts E : VEnvWF E -> ClosedSortTest E -> SortedSortInjectivity E.
Proof.
  intros wf test U G u v wg [w h] ls.
  pose proof (strat_subst_ctx ls wg) as ws.
  pose proof (VIsDefEq_instL (strat_subst_wf ls) h) as k.
  apply (test (map (vinstL (map strat_numeral ls)) G)).
  eapply VDF_trans.
  - apply VDF_symm. exact (strat_seal_eq wf ws (strat_subst_sort _ _ ls u)).
  - eapply VDF_trans.
    + exact (strat_seal_eq wf ws (ex_intro _ (vlevel_inst (map strat_numeral ls) w) k)).
    + exact (strat_seal_eq wf ws (strat_subst_sort _ _ ls v)).
Qed.

Lemma strat_test_heads E : VEnvWF E -> ClosedHeadTest E -> SortedHeadDisjoint E.
Proof.
  intros wf test U G u A B wg [w h].
  pose proof (strat_subst_ctx [] wg) as ws.
  pose proof (VIsDefEq_instL (strat_subst_wf []) h) as k.
  apply (test (map (vinstL []) G) (vlevel_eval [] u) (vinstL [] A) (vinstL [] B)).
  eapply VDF_trans.
  - apply VDF_symm. exact (strat_seal_eq wf ws (strat_subst_sort _ _ [] u)).
  - exact (strat_seal_eq wf ws (ex_intro _ (vlevel_inst [] w) k)).
Qed.

Theorem strat_test_products E : VEnvWF E -> ClosedPiTest E -> SortedPiCancellation E.
Proof. intros wf test U G A B A' B' wg h. exact (test _ _ _ _ _ _ (strat_seal_eq wf wg h)). Qed.

Theorem strat_closed_products_iff E : VEnvWF E -> (SortedPiCancellation E <-> ClosedPiTest E).
Proof.
  intros wf. split; [|apply strat_test_products; exact wf].
  intros pi U G A B A' B' h.
  destruct (strat_unseal_eq wf pi h) as [wg eq]. exact (pi _ _ _ _ _ _ wg eq).
Qed.

Theorem strat_closed_injectivity_iff E :
  VEnvWF E ->
  (DefEqInjectivity E <->
   ClosedSortTest E /\ ClosedPiTest E /\ ClosedHeadTest E /\ StratReverseWeakening E).
Proof.
  intros wf. rewrite (strat_injectivity_iff wf). split.
  - intros [sorts [pi [apart rev]]]. split.
    + intros G n m h.
      destruct (strat_unseal_eq wf pi h) as [wg eq].
      pose proof (sorts _ _ _ _ wg eq []) as levels.
      now rewrite !strat_numeral_eval in levels.
    + split; [exact (proj1 (strat_closed_products_iff wf) pi) |].
      split; [|exact rev]. intros G n A B h.
      destruct (strat_unseal_eq wf pi h) as [wg eq]. exact (apart _ _ _ _ _ wg eq).
  - intros [sorts [pi [apart rev]]].
    exact (conj (strat_test_sorts wf sorts) (conj (strat_test_products wf pi)
      (conj (strat_test_heads wf apart) rev))).
Qed.

Print Assumptions strat_seal_eq.
Print Assumptions strat_unseal_eq.
Print Assumptions strat_test_sorts.
Print Assumptions strat_test_heads.
Print Assumptions strat_closed_products_iff.
Print Assumptions strat_closed_injectivity_iff.
