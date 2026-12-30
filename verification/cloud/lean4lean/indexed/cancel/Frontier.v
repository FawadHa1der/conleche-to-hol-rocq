(** Canonical closed types leave two cases for typed inverse weakening:
    literal products compared at one sort, and functions at a literal
    product whose universe is not identically zero. The constructor case
    reduces to equality of its fields, which are themselves closed types. *)
From Cancel Require Export Canonical.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Joint Require StratPositive.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition product_test := forall U u v A D A' D', vlevel_wf U u ->
  VHasType model U [] (VForallE A D) (VSort v) ->
  VHasType model U [] (VForallE A' D') (VSort v) ->
  VIsDefEqU model U [bottom_at u] (VForallE A D) (VForallE A' D') ->
  VIsDefEq model U [] (VForallE A D) (VForallE A' D') (VSort v).

Definition function_test := forall U u v A D x y, vlevel_wf U u ->
  VHasType model U [] (VForallE A D) (VSort v) -> ~ vlevel_equiv v VLZero ->
  VHasType model U [] x (VForallE A D) ->
  VHasType model U [] y (VForallE A D) ->
  VIsDefEqU model U [bottom_at u] x y ->
  VIsDefEq model U [] x y (VForallE A D).

Lemma bottom_wf U u : vlevel_wf U u -> VCtxWF model U [bottom_at u].
Proof. intro wu. exact (conj I (bottom_type model U u [] wu)). Qed.

Lemma cut_types : product_test -> forall U u v X Y, vlevel_wf U u ->
  VHasType model U [] X (VSort v) -> VHasType model U [] Y (VSort v) ->
  VIsDefEqU model U [bottom_at u] X Y -> VIsDefEq model U [] X Y (VSort v).
Proof.
  intros test U u v X Y wu tx ty h. pose proof (bottom_wf wu) as w.
  destruct (@closed_types U X (ex_intro _ v tx)) as [[i steps]|[steps|(A&D&steps)]].
  - exact (compare_lambda wu tx ty (compare_visible
      (vis_steps steps (vis_sort _ _ i)) w h)).
  - exact (compare_lambda wu tx ty (compare_visible
      (vis_steps steps (vis_box _ _)) w h)).
  - pose proof (@steps_subject U [] _ _ _ I steps tx) as l.
    pose proof (align_eq w (typed_under u tx) h) as xy.
    pose proof (VDF_trans (VDF_symm (VIsDefEq_weak0 [bottom_at u]
      (VEnvWF_closed Retract.wf) l)) xy) as py.
    destruct (pi_head w (ex_intro _ _ py)) as (A'&D'&sy&_).
    pose proof (@steps_subject U [] _ _ _ I sy ty) as r.
    pose proof (VDF_trans py (VIsDefEq_weak0 [bottom_at u]
      (VEnvWF_closed Retract.wf) r)) as pq.
    exact (VDF_trans l (VDF_trans (test U u v A D A' D' wu
      (VIsDefEq_refl_r l) (VIsDefEq_refl_r r) (ex_intro _ _ pq)) (VDF_symm r))).
Qed.

(** Injectivity at the field type suffices for all closed box values.
    The right field can be read directly from the upper equality. *)
Lemma cut_box : product_test -> forall U u x y, vlevel_wf U u ->
  VHasType model U [] x B -> VHasType model U [] y B ->
  VIsDefEqU model U [bottom_at u] x y -> VIsDefEq model U [] x y B.
Proof.
  intros test U u x y wu tx ty h. pose proof (bottom_wf wu) as w.
  destruct (closed_box tx) as (p&_&tp&l).
  pose proof (align_eq w (typed_under u tx) h) as xy.
  pose proof (VDF_trans (VDF_symm (VIsDefEq_weak0 [bottom_at u]
    (VEnvWF_closed Retract.wf) l)) xy) as cy.
  destruct (tag_head w (ex_intro _ _ cy)) as (q&head&fields).
  pose proof (@steps_subject U [] _ _ _ I (proj1 (steps_tag _ _) head) ty) as r.
  destruct (@VHasType_app_inv model U [] _ _ _ Retract.wf I (VIsDefEq_refl_r r))
    as (A&D&tc'&tq').
  pose proof (@argument U [] _ _ _ _ _ _ I tc' tq' (tc Focus.known _)) as tq.
  pose proof (@cut_types test U u VLZero p q wu tp tq (ex_intro _ _ fields)) as pq.
  exact (VDF_trans l (VDF_trans (VDF_appDF (tc Focus.known _) pq) (VDF_symm r))).
Qed.

Lemma cut_function : function_test -> forall U u v A D x y, vlevel_wf U u ->
  VHasType model U [] (VForallE A D) (VSort v) ->
  VHasType model U [] x (VForallE A D) -> VHasType model U [] y (VForallE A D) ->
  VIsDefEqU model U [bottom_at u] x y -> VIsDefEq model U [] x y (VForallE A D).
Proof.
  intros test U u v A D x y wu ty tx fy h.
  destruct (Nat.eq_dec (vlevel_eval (repeat 1 U) v) 0) as [z|nz].
  - pose proof (@VIsDefEq_sort_r model U [] _ _ _ Retract.wf I ty) as wv.
    pose proof (@StratPositive.strat_rank_zero U v wv z) as zero.
    exact (VDF_proofIrrel (VDF_defeqDF (@VDF_sortDF model U [] v VLZero wv I zero) ty)
      tx fy).
  - apply (test U u v A D x y wu ty); [|exact tx|exact fy|exact h].
    intro eq. exact (nz (eq (repeat 1 U))).
Qed.

Theorem frontier_suffices : product_test -> function_test -> typed_bottom.
Proof.
  intros products functions U u T x y wu tx ty h.
  destruct (@VIsDefEq_isType model U [] _ _ _ Retract.wf I tx) as [v tt].
  destruct (@closed_types U T (ex_intro _ v tt)) as [[i s]|[s|(A&D&s)]].
  - pose proof (@steps_subject U [] _ _ _ I s tt) as e.
    exact (VDF_defeqDF (VDF_symm e) (@cut_types products U u i x y wu
      (VDF_defeqDF e tx) (VDF_defeqDF e ty) h)).
  - pose proof (@steps_subject U [] _ _ _ I s tt) as e.
    exact (VDF_defeqDF (VDF_symm e) (@cut_box products U u x y wu
      (VDF_defeqDF e tx) (VDF_defeqDF e ty) h)).
  - pose proof (@steps_subject U [] _ _ _ I s tt) as e.
    exact (VDF_defeqDF (VDF_symm e) (@cut_function functions U u v A D x y wu
      (VIsDefEq_refl_r e) (VDF_defeqDF e tx) (VDF_defeqDF e ty) h)).
Qed.

Theorem frontier_iff : DefEqInjectivity model <-> product_test /\ function_test.
Proof.
  split.
  - intro inj. pose proof (test_to_bottom (proj1 typed_exact inj)) as cut. split.
    + intros U u v A D A' D' wu. exact (cut U u (VSort v) (VForallE A D) (VForallE A' D') wu).
    + intros U u v A D x y wu _ _. exact (cut U u (VForallE A D) x y wu).
  - intros [p f]. exact (down_at_suffices (typed_suffices (frontier_suffices p f))).
Qed.

(** The first test is already contained in the second. Regard a type
    X as the constant family (fun _ : Sort 1 => X). Its product type
    lies in a positive universe even if X is a proposition. Apply the
    recovered equality to Prop to read back the original endpoints. *)
Theorem functions_cover_products : function_test -> product_test.
Proof.
  intros test U u v A D A' D' wu tx ty h.
  set (X := VForallE A D) in *.
  set (Y := VForallE A' D') in *.
  set (P := VSort (VLSucc VLZero)).
  pose proof (VEnvWF_closed Retract.wf) as cl.
  pose proof (proj1 (closed_typed tx)) as cx.
  pose proof (proj1 (closed_typed ty)) as cy.
  pose proof (align_eq (bottom_wf wu) (typed_under u tx) h) as xy.
  pose proof (VIsDefEq_weak P cl xy) as body.
  unfold vlift in body.
  rewrite (@vclosedN_vliftN_eq X _ 0 cx), (@vclosedN_vliftN_eq Y _ 0 cy) in body.
  pose proof (VDF_lamDF (VHasType_sort model U [bottom_at u] (VLSucc VLZero) I) body) as big.
  pose proof (VHasType_sort model U [] (VLSucc VLZero) I) as dom.
  pose proof (@VIsDefEq_sort_r model U [] _ _ _ Retract.wf I tx) as wv.
  pose proof (VHasType_forallE dom (VHasType_sort model U [P] v wv)) as pi.
  pose proof (VIsDefEq_weak0 [P] cl tx) as bx.
  pose proof (VIsDefEq_weak0 [P] cl ty) as by'.
  assert (pos : ~ vlevel_equiv (VLIMax (VLSucc (VLSucc VLZero)) (VLSucc v)) VLZero).
  { intro zero. specialize (zero []). discriminate. }
  pose proof (test U u _ P (VSort v) (VLam P X) (VLam P Y) wu pi pos
    (VHasType_lam dom bx) (VHasType_lam dom by') (ex_intro _ _ big)) as small.
  pose proof (VHasType_sort model U [] VLZero I) as arg.
  pose proof (VDF_trans (VDF_symm (VDF_beta bx arg))
    (VDF_trans (VDF_appDF small arg) (VDF_beta by' arg))) as result.
  unfold vinst0 in result.
  rewrite (@vclosedN_vinst_eq X _ 0 cx), (@vclosedN_vinst_eq Y _ 0 cy) in result.
  exact result.
Qed.

Theorem functions_iff : DefEqInjectivity model <-> function_test.
Proof.
  rewrite frontier_iff. split; [intros [_ h]; exact h|].
  intro h. exact (conj (functions_cover_products h) h).
Qed.

Print Assumptions bottom_wf.
Print Assumptions cut_types.
Print Assumptions cut_box.
Print Assumptions cut_function.
Print Assumptions frontier_suffices.
Print Assumptions frontier_iff.
Print Assumptions functions_cover_products.
Print Assumptions functions_iff.
