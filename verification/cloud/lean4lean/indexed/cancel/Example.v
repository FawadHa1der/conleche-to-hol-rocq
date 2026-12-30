(** A section of the actual target type used in the admission example.
    It agrees with the rejected constant section at every constructor.
    The motive of the outer elimination is the inner type observer,
    which is stuck on a generic variable. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Cancel Require Export Boundary.
From Reach Require Read Focus Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition family := VLam B (Read.observe (VBVar 0)).
Definition method := VLam prop (VSort Read.u1).
Definition project x := Retract.eliminate Read.u3 family method x.
Definition section_term := VLam B (project (VBVar 0)).

Lemma family_type U G : VHasType model U G family (motive Read.u3).
Proof.
  apply (VIsDefEq_weak0 G (VEnvWF_closed Retract.wf)).
  exact (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
    (VHasType_lam (tb Focus.known []) (Focus.observe_type Focus.variable))).
Qed.

Lemma family_beta U G x : VHasType model U G x B ->
  VIsDefEq model U G (VApp family x) (Read.observe x) (VSort Read.u3).
Proof.
  intro hx.
  assert (body : VHasType model U (B::G) (Read.observe (VBVar 0)) (VSort Read.u3)).
  { pose proof (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
      (Focus.observe_type Focus.variable)) as z.
    pose proof (@VCtxLiftN_zero (length G) G [] eq_refl) as lift.
    pose proof (VIsDefEq_weakN (VEnvWF_closed Retract.wf) z (VCtxLiftN_succ B lift)) as big.
    rewrite app_nil_r in big. exact big. }
  pose proof (VDF_beta body hx) as eq.
  change (VIsDefEq model U G (VApp family x) (Read.observe (vliftN 0 0 x)) (VSort Read.u3)) in eq.
  now rewrite vliftN_zero in eq.
Qed.

Lemma method_type U G : VHasType model U G method (vinst0 minor family).
Proof.
  apply (VIsDefEq_weak0 G (VEnvWF_closed Retract.wf)).
  pose proof (@VDF_bvar model 0 _ _ _ (VLookupZero prop [])) as p.
  pose proof (@Retract.control [prop] _ (@strat_cons model 0 [] _ _ I (VHasType_sort model 0 [] VLZero I)) p) as eq.
  pose proof (VDF_trans (family_beta (Retract.tag p)) eq) as cast.
  exact (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
    (VHasType_lam (VHasType_sort model 0 [] VLZero I)
      (VDF_defeqDF (VDF_symm cast) (VHasType_sort model 0 [prop] Read.u1 I)))).
Qed.

Lemma project_type U G x : VHasType model U G x B ->
  VHasType model U G (project x) (Read.observe x).
Proof.
  intro hx. apply (VDF_defeqDF (family_beta hx)).
  rewrite <- (result_eq family method x).
  exact (VHasType_app (VHasType_app (VHasType_app
    (@recursor_type U G Read.u3 I) (family_type U G)) (method_type U G)) hx).
Qed.

Theorem section_type U : VHasType model U [] section_term Read.target.
Proof.
  exact (VHasType_lam (tb Focus.known []) (project_type (@VDF_bvar model U _ _ _ (VLookupZero B [])))).
Qed.

Theorem generic_difference U : ~ VIsDefEqU model U [] section_term Read.value.
Proof.
  intro eq. exact (@value_stuck U [] I (VIsDefEq_refl_r (@align_eq U [] _ _ _ I (section_type U) eq))).
Qed.

Lemma project_steps x p : Steps x (VApp C p) -> Steps (project x) (VSort Read.u1).
Proof.
  intro r. exact (VRTC_tail (VRTC_tail (steps_major Read.u3 family method r)
    (step_iota Read.u3 family method p)) (step_beta prop (VSort Read.u1) p)).
Qed.

Theorem constructor_agreement U G p : VCtxWF model U G -> VHasType model U G p prop ->
  VIsDefEq model U G (VApp section_term (VApp C p)) (VApp Read.value (VApp C p))
    (Read.observe (VApp C p)).
Proof.
  intros wg hp. pose proof (VHasType_app (tc Focus.known G) hp) as tp.
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero B G)) as b.
  pose proof (VDF_beta (project_type b) tp) as left.
  change (VIsDefEq model U G (VApp section_term (VApp C p))
    (project (vliftN 0 0 (VApp C p))) (Read.observe (vliftN 0 0 (VApp C p)))) in left.
  rewrite vliftN_zero in left.
  pose proof (steps_subject wg (project_steps VRTC_rfl) (project_type tp)) as step.
  pose proof (VDF_beta (VHasType_sort model U (B::G) Read.u1 I) tp) as right.
  exact (VDF_trans left (VDF_trans step
    (align_eq wg (VIsDefEq_refl_r step) (ex_intro _ _ (VDF_symm right))))).
Qed.

(** Constructor-preserving recursion. Every extra layer requires both
    an iota and a beta step, including under an enclosing major. *)
Definition relay := Retract.eliminate Read.u1 (VLam B B)
  (VLam prop (VApp C (VBVar 0))).

Lemma relay_type U G x : VHasType model U G x B -> VHasType model U G (relay x) B.
Proof.
  intro hx.
  pose proof (@tb model U Focus.known G) as b.
  pose proof (VHasType_lam b (tb Focus.known _)) as m.
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero prop G)) as p.
  pose proof (VHasType_app (tc Focus.known _) p) as cp.
  pose proof (VHasType_lam (VHasType_sort model U G VLZero I)
    (VDF_defeqDF (VDF_symm (VDF_beta (tb Focus.known _) cp)) cp)) as f.
  pose proof (VHasType_app (VHasType_app (VHasType_app
    (@recursor_type U G Read.u1 I) m) f) hx) as k.
  change (VHasType model U G (relay x) (result_ty (VLam B B) (VLam prop (VApp C (VBVar 0))) x)) in k.
  rewrite result_eq in k. exact (VDF_defeqDF (VDF_beta (tb Focus.known _) hx) k).
Qed.

Fixpoint chain (n : nat) (p : VExpr) :=
  match n with
  | 0 => VApp C p
  | S k => relay (chain k p)
  end.

Lemma chain_steps n p : Steps (chain n p) (VApp C p).
Proof.
  induction n as [|k ih]; [exact VRTC_rfl|].
  pose proof (VRTC_tail (VRTC_tail (steps_major Read.u1 (VLam B B)
    (VLam prop (VApp C (VBVar 0))) ih)
    (step_iota Read.u1 (VLam B B) (VLam prop (VApp C (VBVar 0))) p))
    (step_beta prop (VApp C (VBVar 0)) p)) as path.
  change (Steps (chain (S k) p) (VApp C (vliftN 0 0 p))) in path.
  now rewrite vliftN_zero in path.
Qed.

Lemma chain_type U G n p : VHasType model U G p prop ->
  VHasType model U G (chain n p) B.
Proof.
  intro hp. induction n.
  - exact (VHasType_app (tc Focus.known _) hp).
  - exact (relay_type IHn).
Qed.

Lemma chain_project U G n p : VCtxWF model U G -> VHasType model U G p prop ->
  VHasType model U G (project (chain n p)) (VSort Read.u2).
Proof.
  intros wg hp. pose proof (chain_type n hp) as h.
  pose proof (project_type h) as tx.
  pose proof (steps_subject wg (project_steps (chain_steps n p)) tx) as e.
  exact (VIsDefEq_refl_r (align_eq wg (VHasType_sort model U G Read.u1 I) (ex_intro _ _ (VDF_symm e)))).
Qed.

Lemma chain_visible U G n p : Visible U G (project (chain n p)).
Proof. exact (vis_steps (project_steps (chain_steps n p)) (vis_sort U G Read.u1)). Qed.

Definition selection n := VLam prop (project (chain n (VBVar 0))).
Definition selection_type := VForallE prop (VSort Read.u2).

Lemma selection_typed U n : VHasType model U [] (selection n) selection_type.
Proof.
  pose proof (VHasType_sort model U [] VLZero I) as a.
  exact (VHasType_lam a (chain_project n (@strat_cons model U [] _ _ I a)
    (VDF_bvar (VLookupZero prop [])))).
Qed.

Theorem cancel_selection U u n y : vlevel_wf U u ->
  VHasType model U [] y selection_type ->
  VIsDefEqU model U [] (VLam (bottom_at u) (selection n)) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] (selection n) y selection_type.
Proof.
  intros w h. apply (visible_lambda w (selection_typed U n) h).
  apply vis_lam, chain_visible.
Qed.

(** Arbitrary finite telescopes. Each entry carries an arbitrary closed
    proposition and an independent computation depth. No visibility or
    normalization assumption is made on any proposition. *)
Definition fields := list (nat * VExpr).
Definition legal U (xs : fields) :=
  Forall (fun z => VHasType model U [] (snd z) prop) xs.

Fixpoint telescope (xs : fields) :=
  match xs with
  | [] => VSort Read.u1
  | (n,p)::rest => VForallE (project (chain n p)) (telescope rest)
  end.

Lemma telescope_visible U G xs : Visible U G (telescope xs).
Proof.
  revert G. induction xs as [|[n p] rest ih]; intro G.
  - apply vis_sort.
  - apply vis_pi; [apply chain_visible|apply ih].
Qed.

Lemma telescope_type U xs : legal U xs -> VHasType model U [] (telescope xs) (VSort Read.u2).
Proof.
  intro ok. induction ok as [|[n p] rest hp _ ih].
  - exact (VHasType_sort model U [] Read.u1 I).
  - pose proof (@chain_project U [] n p I hp) as d.
    pose proof (VIsDefEq_weak0 [project (chain n p)] (VEnvWF_closed Retract.wf) ih) as f.
    exact (VDF_defeqDF (@VDF_sortDF model U [] (VLIMax Read.u2 Read.u2) Read.u2 (conj I I) I
      (fun _ => eq_refl)) (VHasType_forallE d f)).
Qed.

Theorem cancel_telescope U u xs y : vlevel_wf U u -> legal U xs ->
  VHasType model U [] y (VSort Read.u2) ->
  VIsDefEqU model U [] (VLam (bottom_at u) (telescope xs)) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] (telescope xs) y (VSort Read.u2).
Proof.
  intros w ok ty. exact (visible_lambda w (telescope_type ok) ty (telescope_visible _ _ _)).
Qed.

(** A concrete infinite family. The field itself ends in a variable,
    so these examples do not follow by demanding a visible field. *)
Definition sample n := repeat (n,strat_bottom) n.

Theorem sample_typed U n : VHasType model U [] (telescope (sample n)) (VSort Read.u2).
Proof.
  apply telescope_type. unfold legal, sample.
  generalize n at 2. intro k. induction k as [|j hj]; [constructor|].
  constructor; [apply strat_bottom_typed|exact hj].
Qed.

Print Assumptions family_type.
Print Assumptions family_beta.
Print Assumptions method_type.
Print Assumptions project_type.
Print Assumptions section_type.
Print Assumptions generic_difference.
Print Assumptions project_steps.
Print Assumptions constructor_agreement.
Print Assumptions relay_type.
Print Assumptions chain_steps.
Print Assumptions chain_type.
Print Assumptions chain_project.
Print Assumptions chain_visible.
Print Assumptions selection_typed.
Print Assumptions cancel_selection.
Print Assumptions telescope_visible.
Print Assumptions telescope_type.
Print Assumptions cancel_telescope.
Print Assumptions sample_typed.
