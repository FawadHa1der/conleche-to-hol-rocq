(** The target of the semantics matters. At the empty target there
    is no need to reflect neutral variables. Hence the constructor case
    of Box is forced, with no classical reasoning or normalization axiom. *)
From LeanPort Require Import PatternConfluence.
From Cancel Require Export Pointwise.
From Reach Require Read Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition closed_site U : Site :=
  {| arity := U; target := []; values := []; site_wf := I |}.

Theorem closed_box U x : VHasType model U [] x B ->
  exists p, Steps x (VApp C p) /\ VHasType model U [] p prop /\
    VIsDefEq model U [] x (VApp C p) B.
Proof.
  intro tx. pose proof (@observe_term (closed_site U) x x B tx) as h.
  apply (mem_ext box_code) in h.
  destruct h as [[opened _]|[p [q [[seen e] [_ [_ pq]]]]]].
  - contradiction (opened eq_refl).
  - exists p. split; [apply steps_tag; exact seen|].
    exact (conj (VIsDefEq_refl_l pq) e).
Qed.

Theorem closed_agreement U x : VHasType model U [] x B ->
  VIsDefEq model U [] (good x) (candidate x) (Read.observe x).
Proof.
  intro tx. destruct (closed_box tx) as [p [s _]].
  exact (@align_eq U [] _ _ _ I (good_at tx)
    (proj2 (@agreement_exact U [] x I tx) (ex_intro _ p s))).
Qed.

Theorem closed_rebuild U x : VHasType model U [] x B ->
  VIsDefEq model U [] x (Retract.wrap x) B.
Proof.
  intro tx. destruct (closed_box tx) as [p [s [tp e]]].
  assert (h : VHasType model U [] (Retract.extract x) prop).
  { pose proof (VHasType_app (VHasType_app
      (@recursor_type U [] Read.u1 I) (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
      (Retract.family_ok []))) (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
      (Retract.field_ok []))) as pre.
    pose proof (VHasType_app pre tx) as ty.
    change (VHasType model U [] (Retract.extract x)
      (result_ty Retract.family Retract.field x)) in ty. rewrite result_eq in ty.
    exact (VDF_defeqDF (VDF_beta (VHasType_sort model U [B] VLZero I) tx) ty). }
  assert (k : Steps (Retract.extract x) p).
  { pose proof (VRTC_tail (VRTC_tail (steps_major Read.u1 Retract.family Retract.field s)
      (step_iota Read.u1 Retract.family Retract.field p))
      (step_beta prop (VBVar 0) p)) as path.
    change (Steps (Retract.extract x) (vliftN 0 0 p)) in path.
    now rewrite vliftN_zero in path. }
  exact (VDF_trans e (VDF_symm (VDF_appDF (tc Focus.known _)
    (@steps_subject U [] _ _ _ I k h)))).
Qed.

Theorem pointwise_without_function_equality U :
  (forall x, VHasType model U [] x B ->
    VIsDefEq model U [] (good x) (candidate x) (Read.observe x)) /\
  ~ VIsDefEqU model U [] section_term Read.value /\
  ~ VHasType model U [] Read.value Read.target.
Proof. split; [apply closed_agreement|exact (conj (@generic_difference U) (@value_stuck U [] I))]. Qed.

Theorem each_closed_input U :
  (forall x, VHasType model U [] x B ->
    VHasType model U [] (candidate x) (Read.observe x)) /\
  ~ VHasType model U [] Read.value Read.target.
Proof.
  split; [|exact (@value_stuck U [] I)].
  intros x h. exact (VIsDefEq_refl_r (closed_agreement h)).
Qed.


(** Even at one common nondependent function type, the family of
    applications at every closed argument is not jointly injective. *)
Definition identity := VLam B (VBVar 0).
Definition rebuild := VLam B (Retract.wrap (VBVar 0)).
Definition endo := VForallE B B.

Theorem closed_extensionality_fails :
  VHasType model 0 [] identity endo /\
  VHasType model 0 [] rebuild endo /\
  (forall x, VHasType model 0 [] x B ->
    VIsDefEq model 0 [] (VApp identity x) (VApp rebuild x) B) /\
  ~ VIsDefEqU model 0 [] identity rebuild.
Proof.
  pose proof (@tb model 0 Focus.known []) as b.
  split; [exact (VHasType_lam b Focus.variable)|].
  split; [exact (VHasType_lam b (proj1 Retract.eta_absent))|].
  split; [|exact Retract.closed_eta_absent].
  intros x tx. pose proof (VDF_beta Focus.variable tx) as l.
  pose proof (VDF_beta (proj1 Retract.eta_absent) tx) as r.
  change (VIsDefEq model 0 [] (VApp identity x) (vliftN 0 0 x) B) in l.
  change (VIsDefEq model 0 [] (VApp rebuild x) (Retract.wrap (vliftN 0 0 x)) B) in r.
  rewrite vliftN_zero in l,r.
  exact (VDF_trans l (VDF_trans (closed_rebuild tx) (VDF_symm r))).
Qed.

(** Closed types cannot be stuck. This theorem is weak-head only. *)
Theorem closed_types U X : VIsType model U [] X ->
  (exists v, Steps X (VSort v)) \/ Steps X B \/
  exists A D, Steps X (VForallE A D).
Proof.
  intros [u h].
  pose proof (@observe_term (closed_site U) X X (VSort u) h) as s.
  apply mem_sort in s. pose proof (mem_code s) as code.
  inversion code; subst.
  - exfalso. match goal with H : OpenSite _ |- _ => exact (H eq_refl) end.
  - match goal with H : Wh X (HSort ?v) |- _ =>
      destruct (wh_steps H) as [z [k e]]; cbn [Canonical] in e; subst z; left; now exists v end.
  - right. right. eexists. eexists. apply steps_pi. eassumption.
  - right. right. eexists. eexists. apply steps_pi. eassumption.
  - match goal with H : Wh X HB |- _ =>
      destruct (wh_steps H) as [z [k e]]; cbn [Canonical] in e; subst z; right; now left end.
Qed.

Print Assumptions closed_box.
Print Assumptions closed_agreement.
Print Assumptions closed_rebuild.
Print Assumptions pointwise_without_function_equality.
Print Assumptions each_closed_input.
Print Assumptions closed_extensionality_fails.
Print Assumptions closed_types.
