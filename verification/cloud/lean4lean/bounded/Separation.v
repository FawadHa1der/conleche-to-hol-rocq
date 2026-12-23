(** A proper initial segment of length two in an actual VEnvDeclsWF
    history. The motive may contain parameters as long as its value
    is constantly one. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratPositive Elimination
  GenericRank ErasedRank Unbounded CollapseExact CollapseTest Spectrum
  LowRank TransferRule RankTransfer Pullback Universal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma factor_rank D E : Factor D E -> RankUnique D -> RankUnique E.
Proof.
  intros h uniq. induction h.
  - exact (rank_included H0 IHh).
  - exact (rank_constants H H0 H1 IHh).
  - exact uniq.
Qed.

Lemma selector_one : at_number selector_env 1.
Proof.
  exists (projection_type (VLSucc VLZero)).
  exact (@VIsDefEq_extra0 selector_env selector_rule selector_wf (or_introl eq_refl)).
Qed.

Lemma low_factor E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  vlevel_equiv v (VLSucc VLZero) -> Factor selector_env E.
Proof.
  intros w add ev.
  apply (@factor_erasing_rule E U v selector_rule w add selector_wf).
  apply (proj2 (projections_iff selector_wf w)).
  apply (proj1 (erased_rank_iff selector_wf w)).
  intros G T x y wg ty tx ty'.
  exact (@numeric_erasure selector_env 1 U selector_wf selector_one G T x y wg
    (VDF_defeqDF (@VDF_sortDF selector_env U G v (VLSucc VLZero) w I ev) ty) tx ty').
Qed.

Section UpperBound.
Context {E:VEnv} (h : Pull E selector_env).

Theorem low_sort_inv U G u v :
  VCtxWF E U G -> VIsDefEqU E U G (VSort u) (VSort v) -> vlevel_equiv u v.
Proof.
  intros wg [T eq]. destruct (h wg eq) as [f [K [m [wk e]]]].
  rewrite ! (cm_sort m) in e. exact (selector_sort_inv wk (ex_intro _ _ e)).
Qed.

Theorem low_sort_pi U G u A B :
  VCtxWF E U G -> ~ VIsDefEqU E U G (VSort u) (VForallE A B).
Proof.
  intros wg [T eq]. destruct (h wg eq) as [f [K [m [wk e]]]].
  rewrite (cm_sort m), (cm_pi m) in e. exact (selector_sort_pi wk (ex_intro _ _ e)).
Qed.

Theorem low_no_sort U G u :
  VCtxWF E U G -> ~ VHasType E U G (VSort u) (VSort VLZero).
Proof.
  intros wg ty. destruct (h wg ty) as [f [K [m [wk e]]]].
  rewrite ! (cm_sort m) in e. exact (selector_no_sort wk e).
Qed.

Theorem low_not_collapsed : VEnvWF E -> ~ collapsed E.
Proof.
  intros wf c. exact (@low_no_sort 1 [] (VLParam 0) I (proj2 (sort_test wf) c)).
Qed.

(** Prop and (Π _ : Prop, Prop) both live in Sort 1.
    Rank two erasure would equate them there. *)
Theorem low_two : VEnvWF E -> ~ at_number E 2.
Proof.
  intros wf two.
  pose proof (VHasType_sort E 0 [] VLZero I) as z.
  pose proof (VHasType_forallE z (VHasType_sort E 0 [VSort VLZero] VLZero I)) as p.
  pose proof (VDF_defeqDF
    (@VDF_sortDF E 0 [] (VLIMax (VLSucc VLZero) (VLSucc VLZero))
      (VLSucc VLZero) (conj I I) I (fun _ => eq_refl)) p) as pp.
  pose proof (@numeric_erasure E 2 0 wf two [] _ _ _ I
    (VHasType_sort E 0 [] (VLSucc VLZero) I) z pp) as e.
  exact (@low_sort_pi 0 [] _ _ _ I (ex_intro _ _ e)).
Qed.
End UpperBound.

(** A concrete failure of domain cancellation at the smallest sort.
    Neither the sort/product confusion nor the rank mismatch is derivable. *)
Theorem low_probe E : VEnvWF E -> at_number E 1 -> Pull E selector_env ->
  VIsDefEq E 0 [] (strat_probe (VSort VLZero)) (strat_probe strat_bottom) (VSort VLZero)
  /\ ~ VIsDefEqU E 0 [] (VSort VLZero) strat_bottom.
Proof.
  intros wf one h. split.
  - apply (@numeric_erasure E 1 0 wf one [] (VSort VLZero) _ _ I
      (VHasType_sort E 0 [] VLZero I)).
    + exact (@strat_prop_product E 0 [] _ _ _ (VLSucc VLZero) I
        (VHasType_sort E 0 [] VLZero I) (strat_bottom_typed E 0 _)).
    + exact (@strat_prop_product E 0 [] _ _ _ VLZero I
        (strat_bottom_typed E 0 []) (strat_bottom_typed E 0 _)).
  - exact (@low_sort_pi E h 0 [] _ _ _ I).
Qed.

Section Bounded.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E)
  (ev:vlevel_equiv v (VLSucc VLZero)).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).
Let small := low_factor w add ev.
Let h := factor_pull small.

Lemma low_one : at_number E 1.
Proof.
  apply (unsafe_one w add). unfold safe_target. rewrite ev. reflexivity.
Qed.

Theorem numeric_cutoff n : at_number E n <-> n <= 1.
Proof.
  split.
  - intro eq. destruct n as [|[|n]]; try lia.
    exfalso. exact (low_two h wf (@downward E (S (S n)) 2 wf ltac:(lia) eq)).
  - intro le. exact (@downward E 1 n wf le low_one).
Qed.

Theorem exact_cutoff W u : vlevel_wf W u ->
  (equal_selectors E W u <-> forall ls, vlevel_eval ls u <= 1).
Proof.
  intro wu. rewrite (selector_spectrum wf wu).
  pose proof (ceiling_spec u) as hs. destruct (ceiling u) as [n|].
  - rewrite numeric_cutoff. split; [intros le ls; now rewrite hs|].
    intro le. now rewrite <- (hs []).
  - split; [intro c; exfalso; exact (low_not_collapsed h wf c)|].
    intro le. destruct (hs 2) as [ls big]. specialize (le ls). lia.
Qed.

Theorem bounded_separation :
  universal_programs E /\ ~ collapsed E /\ RankUnique E /\
  SortedSortInjectivity E /\ SortedHeadDisjoint E /\ ~ SortedPiCancellation E.
Proof.
  split.
  - apply (proj2 (universal_exact w add)). unfold safe_target. rewrite ev. reflexivity.
  - split; [exact (low_not_collapsed h wf)|].
    split; [exact (factor_rank small rank_selector)|].
    split.
    + intros W G x y wg [l eq]. exact (low_sort_inv h wg (ex_intro _ _ eq)).
    + split.
      * intros W G x A B wg [l eq]. exact (low_sort_pi h wg (ex_intro _ _ eq)).
      * intro pi. destruct (low_probe wf low_one h) as [eq apart].
        destruct (@strat_probe_of_pi E pi 0 [] _ _ I eq) as [l clash].
        exact (apart (ex_intro _ _ clash)).
Qed.
End Bounded.

Theorem first_bounded_history :
  exists E, VEnvDeclsWF [VDInduct (Elim.decl 0 (VLSucc VLZero))] E /\
    universal_programs E /\ ~ collapsed E /\ RankUnique E /\
    (forall n, at_number E n <-> n <= 1).
Proof.
  destruct (exists_addInduct (@Elim.declaration_wf 0 (VLSucc VLZero) I)) as [E a].
  destruct (@bounded_separation E 0 (VLSucc VLZero) I a (vlevel_equiv_refl _)) as [p [q [r _]]].
  exists E. exact (conj (@Elim.step 0 (VLSucc VLZero) E I a)
    (conj p (conj q (conj r (@numeric_cutoff E 0 (VLSucc VLZero) I a (vlevel_equiv_refl _)))))).
Qed.

Print Assumptions factor_rank.
Print Assumptions selector_one.
Print Assumptions low_factor.
Print Assumptions low_sort_inv.
Print Assumptions low_sort_pi.
Print Assumptions low_no_sort.
Print Assumptions low_not_collapsed.
Print Assumptions low_two.
Print Assumptions low_probe.
Print Assumptions low_one.
Print Assumptions numeric_cutoff.
Print Assumptions exact_cutoff.
Print Assumptions bounded_separation.
Print Assumptions first_bounded_history.
