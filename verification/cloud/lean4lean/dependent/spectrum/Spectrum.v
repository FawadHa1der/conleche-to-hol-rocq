(** The Church-selector spectrum of any well-formed LeanPort theory.
    Every level is either constant or unbounded. In the latter case
    observing equality of selectors decides full collapse. In the former
    case the equalities form a downward closed set of numerical ranks. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import ErasedRank GenericRank Unbounded CollapseTest
  StratChain StratClosed StratPositive StratGeneric Elimination EliminationExact EliminationWitness.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint ceiling v : option nat :=
  match v with
  | VLZero => Some 0
  | VLParam _ => None
  | VLSucc u => option_map S (ceiling u)
  | VLMax u w =>
      match ceiling u, ceiling w with
      | Some i, Some j => Some (Nat.max i j)
      | _, _ => None
      end
  | VLIMax u w =>
      match ceiling w with
      | Some 0 => Some 0
      | Some (S j) => option_map (fun i => Nat.max i (S j)) (ceiling u)
      | None => None
      end
  end.

Theorem ceiling_spec v :
  match ceiling v with
  | Some n => forall ls, vlevel_eval ls v = n
  | None => unbounded v
  end.
Proof.
  induction v as [|u hu|u hu w hw|u hu w hw|i]; cbn [ceiling].
  - reflexivity.
  - destruct (ceiling u) as [i|]; cbn.
    + intro ls. now rewrite hu.
    + intro n. destruct (hu n) as [ls h]. exists ls. cbn. lia.
  - destruct (ceiling u) as [i|], (ceiling w) as [j|]; cbn.
    + intro ls. now rewrite hu, hw.
    + intro n. destruct (hw n) as [ls h]. exists ls. cbn. lia.
    + intro n. destruct (hu n) as [ls h]. exists ls. cbn. lia.
    + intro n. destruct (hu n) as [ls h]. exists ls. cbn. lia.
  - destruct (ceiling w) as [[|j]|].
    + intro ls. cbn. now rewrite hw.
    + destruct (ceiling u) as [i|]; cbn.
      * intro ls. now rewrite hu, hw.
      * intro n. destruct (hu n) as [ls h]. exists ls. cbn. rewrite hw. unfold vlevel_imax_nat. lia.
    + intro n. destruct (hw n) as [ls h]. exists ls. cbn.
      unfold vlevel_imax_nat. destruct (vlevel_eval ls w); lia.
  - intro n. exists (repeat n (S i)). cbn [vlevel_eval]. rewrite nth_repeat_lt by lia. lia.
Qed.

Theorem ceiling_none v : ceiling v = None <-> unbounded v.
Proof.
  pose proof (ceiling_spec v) as s. destruct (ceiling v) as [i|]; [|tauto].
  split; [discriminate|]. intro h. destruct (h (S i)) as [ls big].
  rewrite s in big. lia.
Qed.

Theorem ceiling_some v n : ceiling v = Some n <-> vlevel_equiv v (strat_numeral n).
Proof.
  pose proof (ceiling_spec v) as s. destruct (ceiling v) as [i|].
  - split; [intros eq ls;injection eq as ->; now rewrite s,strat_numeral_eval|].
    intro h. specialize (h []). rewrite s,strat_numeral_eval in h. congruence.
  - split; [discriminate|]. intro h. destruct (s (S n)) as [ls big].
    rewrite h,strat_numeral_eval in big. lia.
Qed.

Definition equal_selectors E U v :=
  VIsDefEqU E U [] (projection v 1) (projection v 0).
Definition at_number E n := equal_selectors E 0 (strat_numeral n).

Lemma numeric_erasure {E n U} :
  VEnvWF E -> at_number E n -> erased_rank E U (strat_numeral n).
Proof.
  intros wf eq.
  pose proof (proj1 (projections_untyped_iff wf (strat_numeral_wf n)) eq
    U [] eq_refl (Forall_nil _)) as er.
  rewrite <- (vlevel_inst_params (strat_numeral_wf n)). exact er.
Qed.

Theorem selector_spectrum {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (equal_selectors E U v <-> match ceiling v with
    | Some n => at_number E n
    | None => collapsed E
    end).
Proof.
  intros wf w. destruct (ceiling v) as [n|] eqn:c.
  - apply ceiling_some in c.
    unfold equal_selectors. rewrite (projections_untyped_iff wf w).
    split.
    + intro irr. unfold at_number,equal_selectors.
      rewrite (projections_untyped_iff wf (strat_numeral_wf n)),
        <- (erased_rank_iff wf (strat_numeral_wf n)).
      set (vs := repeat VLZero U).
      assert (ok : Forall (vlevel_wf 0) vs).
      { apply Forall_forall. intros a ha. apply repeat_spec in ha. now subst a. }
      specialize (irr 0 vs (repeat_length _ _) ok).
      pose proof (vlevel_inst_equiv vs c) as e.
      assert (z : vlevel_inst vs (strat_numeral n) = strat_numeral n).
      { clear. induction n; cbn; congruence. }
      rewrite z in e. intros G T x y wg ty a b.
      exact (irr G T x y wg (VDF_defeqDF (@VDF_sortDF E 0 G _ _
        (strat_numeral_wf n) (vlevel_inst_wf_any v ok) (vlevel_equiv_symm e)) ty) a b).
    + intro h. apply (proj1 (erased_rank_iff wf w)).
      intros G T x y wg ty a b.
      exact (@numeric_erasure E n U wf h G T x y wg (VDF_defeqDF (@VDF_sortDF E U G _ _
        w (@vlevel_wf_mono 0 U _ (Nat.le_0_l _) (strat_numeral_wf n)) c) ty) a b).
  - exact (selector_test wf w (proj1 (ceiling_none v) c)).
Qed.

Lemma at_zero E : VEnvWF E -> at_number E 0.
Proof.
  intro wf. apply (proj2 (projections_untyped_iff wf (strat_numeral_wf 0))).
  exact (@erased_zero E 0 _ (vlevel_equiv_refl _)).
Qed.

Theorem downward E n k :
  VEnvWF E -> k <= n -> at_number E n -> at_number E k.
Proof.
  intros wf le h. destruct k as [|k]; [exact (at_zero wf)|].
  destruct n as [|[|n]]; [lia|replace (S k) with 1 by lia; exact h|].
  apply (proj2 (projections_untyped_iff wf (strat_numeral_wf (S k)))).
  apply (proj1 (erased_rank_iff wf (strat_numeral_wf (S k)))).
  intros G T x y wg ty a b.
  set (d := strat_numeral n).
  set (A := VSort (VLSucc d)).
  pose proof (VHasType_sort E 0 G (VLSucc d) (strat_numeral_wf n)) as dom.
  pose proof (VHasType_sort E 0 G d (strat_numeral_wf n)) as point.
  pose proof (VEnvWF_closed wf) as cl.
  assert (tp : VHasType E 0 G (VForallE A (vlift T)) (VSort (strat_numeral (S (S n))))).
  { eapply VDF_defeqDF; [|exact (VHasType_forallE dom (VIsDefEq_weak A cl ty))].
    apply VDF_sortDF; [split;[exact (strat_numeral_wf n)|exact (strat_numeral_wf k)]
                     |exact (strat_numeral_wf (S (S n)))|].
    intro ls. unfold d. cbn [vlevel_eval]. rewrite !strat_numeral_eval.
    unfold vlevel_imax_nat. destruct k; cbn; lia. }
  pose proof (VIsDefEq_weak A cl a) as x'.
  pose proof (VIsDefEq_weak A cl b) as y'.
  pose proof (@numeric_erasure E _ 0 wf h G _ _ _ wg tp
    (VHasType_lam dom x') (VHasType_lam dom y')) as eq.
  pose proof (VDF_trans (VDF_symm (VDF_beta x' point))
    (VDF_trans (VDF_appDF eq point) (VDF_beta y' point))) as out.
  rewrite !vinst0_vlift in out. exact out.
Qed.

Print Assumptions ceiling_spec.
Print Assumptions ceiling_none.
Print Assumptions ceiling_some.
Print Assumptions selector_spectrum.
Print Assumptions at_zero.
Print Assumptions downward.

(** The first positive level is a universal obstruction. No decidability
    or excluded middle on the derivability relation is needed. *)
Theorem first_positive E :
  VEnvWF E ->
  ((exists U v, vlevel_wf U v /\ ~ vlevel_equiv v VLZero /\ equal_selectors E U v)
   <-> at_number E 1).
Proof.
  intro wf. split.
  - intros [U [v [w [nz eq]]]]. apply (selector_spectrum wf w) in eq.
    destruct (ceiling v) as [[|n]|] eqn:c.
    + exfalso. exact (nz (proj1 (ceiling_some _ _) c)).
    + exact (@downward E (S n) 1 wf ltac:(lia) eq).
    + apply (proj2 (projections_untyped_iff wf (strat_numeral_wf 1))).
      apply (proj1 (erased_rank_iff wf (strat_numeral_wf 1))).
      exact (proj1 (collapse_iff_erasure wf) eq 0 _ (strat_numeral_wf 1)).
  - intro eq. exists 0,(strat_numeral 1).
    split; [apply strat_numeral_wf|]. split; [intro h;discriminate (h [])|exact eq].
Qed.

Theorem positive_witness E :
  VEnvWF E -> at_number E 1 ->
  VHasType E 0 [] witness strat_bottom.
Proof.
  intros wf eq. pose proof (strat_bottom_typed E 0 []) as bot.
  pose proof (@strat_prop_product E 0 [] _ _ _ VLZero I bot
    (strat_bottom_typed E 0 [strat_bottom])) as tt.
  pose proof (@numeric_erasure E 1 0 wf eq [] (VSort VLZero)
    _ _ I (VHasType_sort E 0 [] VLZero I) tt bot) as clash.
  exact (VDF_defeqDF clash
    (VHasType_lam bot (@VHasType_bvar E 0 [strat_bottom] 0 _ (VLookupZero strat_bottom [])))).
Qed.

(** Each level-dependent member of this family is classified by the
    very same monomorphic equality, with no choice of specialization. *)
Corollary recursor_one_test E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  (DefEqInjectivity E <-> ~ at_number E 1).
Proof.
  intros w add. pose proof (VEnvDeclsWF_to_VEnvWF (Elim.step w add)) as wf.
  split; [intros inj h;exact (@witness_forbidden E 0 wf inj (positive_witness wf h))|].
  intro h. apply (proj2 (elimination_exact w add)).
  destruct (safe_target U v) eqn:b.
  - unfold safe_target in b. apply (strat_rank_zero w). now apply Nat.eqb_eq.
  - exfalso. apply h. apply (proj1 (first_positive wf)). exists U,v.
    split; [exact w|]. split.
    + intro same. unfold safe_target in b. rewrite same in b. discriminate.
    + exact (proj2 (projections_untyped_iff wf w) (recursor_erases w add)).
Qed.

Print Assumptions first_positive.
Print Assumptions positive_witness.
Print Assumptions recursor_one_test.
