(** The numerical limit admits every bounded sort as a proposition
    and as an operator on any typable argument. A single graph token
    excludes both uses at every unbounded level. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric Spectrum Universal Overlap
  Fragment ConstantGraph Promote Eventual NumericLimit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Definition finite_part a :=
  match a with fixed k => Some k | growing _ => None end.

Lemma classify_ceiling u : ceiling u = finite_part (classify u).
Proof.
  induction u as [|u a|u a v b|u a v b|i]; cbn [ceiling classify]; try reflexivity.
  - rewrite a. destruct (classify u); reflexivity.
  - rewrite a, b. destruct (classify u), (classify v); reflexivity.
  - rewrite a, b. destruct (classify u), (classify v) as [[|m]|m]; reflexivity.
Qed.

Lemma marker u : L u (ty atom) <-> ceiling u = None.
Proof.
  rewrite classify_ceiling. unfold L. destruct (classify u) as [k|k].
  - split; [intros [[e _]|[h _]]; cbn in *; lia|discriminate].
  - split; [reflexivity|]. intro h. right. split; [cbn [rank]; lia|constructor].
Qed.

(** This direction needs no assumption on the context. Testing an
    existing typing derivation at the empty assignment suffices. *)
Lemma bounded_type W G u T :
  VHasType E W G (VSort u) T ->
  ~ ConstantGraph.denote L interpret (fun _ _ => False) T (ty (ty atom)) ->
  exists k, ceiling u = Some k.
Proof.
  intros h excluded. destruct (ceiling u) as [k|] eqn:a; [now exists k|].
  pose proof (proj2 (ConstantGraph.sound hierarchy signature_valid rules_valid
    h (ConstantGraph.env_empty L interpret G))) as t.
  exfalso. exact (excluded (proj1 t (ty atom) (proj2 (marker u) a))).
Qed.

Theorem sort_iff W G u :
  VCtxWF E W G ->
  (VHasType E W G (VSort u) prop <-> vlevel_wf W u /\ exists k, ceiling u = Some k).
Proof.
  intro wg. split.
  - intro h. split; [exact (VIsDefEq_sort_inv_l h)|].
    apply (bounded_type h). intros [[e _]|[a _]]; cbn in *; lia.
  - intros [wu [k c]].
    apply (@Fragment.sort_prop E (k+3) wf (all_numbers (k+3)) ltac:(lia)
      W G u wg); [|exact wu].
    pose proof (ceiling_spec u) as bound. rewrite c in bound.
    intro ls. rewrite bound. lia.
Qed.

(** In the positive direction, cast the operator to a function type
    with the actual argument's type as domain. This also covers
    arguments whose own levels are unbounded. *)
Lemma typed_application W G u x P :
  VCtxWF E W G -> vlevel_wf W u -> (exists k, ceiling u = Some k) ->
  VExprWF E W G x -> VHasType E W G P prop ->
  VHasType E W G (VApp (VSort u) x) P.
Proof.
  intros wg wu finite [T tx] p.
  pose proof (proj2 (sort_iff u wg) (conj wu finite)) as f.
  pose proof (prop_self wf (all_numbers 3) wg) as form.
  destruct (VIsDefEq_isType wf wg tx) as [v a].
  pose proof (strat_prop_product (VIsDefEq_sort_r wf wg a) a
    (VIsDefEq_weak T (VEnvWF_closed wf) p)) as prod.
  pose proof (VHasType_app (prop_cast wf (all_numbers 1) wg form prod f) tx) as out.
  now rewrite vinst0_vlift in out.
Qed.

Theorem sort_application_iff W G u x :
  VCtxWF E W G ->
  (VExprWF E W G (VApp (VSort u) x) <->
    vlevel_wf W u /\ (exists k, ceiling u = Some k) /\ VExprWF E W G x).
Proof.
  intro wg. split.
  - intro h. destruct (VExprWF_app_inv wf wg h) as [A [B [f tx]]].
    split; [exact (VIsDefEq_sort_inv_l f)|]. split; [|now exists A].
    apply (bounded_type f). exact (fun h => h).
  - intros [wu [finite ok]]. exists strat_bottom.
    exact (typed_application wg wu finite ok (strat_bottom_typed E W G)).
Qed.

Theorem typed_pair W G u P :
  VCtxWF E W G -> vlevel_wf W u -> (exists k, ceiling u = Some k) ->
  VHasType E W G P prop -> VHasType E W G (VApp (VSort u) (VSort u)) P.
Proof.
  intros wg wu finite p.
  exact (typed_application wg wu finite (ex_intro _ _ (VHasType_sort E W G u wu)) p).
Qed.

Theorem pair_iff W G u :
  VCtxWF E W G -> vlevel_wf W u ->
  (VExprWF E W G (VApp (VSort u) (VSort u)) <-> exists k, ceiling u = Some k).
Proof.
  intros wg wu. rewrite sort_application_iff by exact wg. split.
  - intros [_ [b _]]. exact b.
  - intro b. exact (conj wu (conj b (ex_intro _ _ (VHasType_sort E W G u wu)))).
Qed.

Print Assumptions classify_ceiling.
Print Assumptions marker.
Print Assumptions bounded_type.
Print Assumptions sort_iff.
Print Assumptions typed_application.
Print Assumptions sort_application_iff.
Print Assumptions typed_pair.
Print Assumptions pair_iff.
