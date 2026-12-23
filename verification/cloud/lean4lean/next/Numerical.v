(** With no free level variables, agreement at every numerical
    selector is equivalent to collapse on all legal syntax, even in
    open term contexts and with arbitrary declared constants. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratClosed StrengthClosed
  Spectrum GenericRank Overlap Universal Diagonal CollapseExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Definition numerical (E : VEnv) := forall G x y T, VCtxWF E 0 G ->
  (VIsDefEq E 0 G x y T <->
   Legal E 0 (length G) x /\ Legal E 0 (length G) y /\ Legal E 0 (length G) T).

Section All.
Context {E : VEnv} (wf : VEnvWF E) (sel : forall n, at_number E n).

Lemma numerical_prop G x :
  VCtxWF E 0 G -> VExprWF E 0 G x -> VHasType E 0 G x prop.
Proof.
  intros wg [T tx]. destruct (VIsDefEq_isType wf wg tx) as [u tu].
  pose proof (VIsDefEq_sort_r wf wg tu) as wu.
  set (k := vlevel_eval [] u).
  assert (eq : vlevel_equiv u (strat_numeral k)).
  { rewrite <- (vlevel_inst_params wu) at 1.
    exact (strat_subst_eval [] u). }
  pose proof (VDF_defeqDF (@VDF_sortDF E 0 G _ _ wu (strat_numeral_wf k) eq) tu) as tk.
  pose proof (@below_bottom E 0 G (k + 3) k T wf (sel _) ltac:(lia) ltac:(lia) wg tk) as path.
  exact (prop_cast wf (sel 1) wg (strat_bottom_typed E 0 G) (prop_self wf (sel 3) wg)
    (cast_apply path tx)).
Qed.

Lemma numerical_legal G e :
  VCtxWF E 0 G -> Legal E 0 (length G) e -> VHasType E 0 G e prop.
Proof.
  revert G. induction e as [i|u|c ls|f ih x jh|A ih b jh|A ih b jh];
    intros G wg h.
  - destruct (legal_lookup h) as [T t].
    exact (numerical_prop wg (ex_intro _ _ (VDF_bvar t))).
  - exact (numerical_prop wg (ex_intro _ _ (VHasType_sort E 0 G u h))).
  - destruct h as [ci [hc [hs hl]]].
    exact (numerical_prop wg (ex_intro _ _ (@VHasType_const E 0 G c ci ls hc hs hl))).
  - exact (closed_application wf (sel 1) wg (prop_self wf (sel 3) wg)
      (ih G wg (proj1 h)) (jh G wg (proj2 h))).
  - pose proof (ih G wg (proj1 h)) as a.
    exact (numerical_prop wg (ex_intro _ _
      (VHasType_lam a (jh _ (strat_cons wg a) (proj2 h))))).
  - pose proof (ih G wg (proj1 h)) as a.
    exact (@strat_prop_product E 0 G _ _ _ VLZero I a
      (jh _ (strat_cons wg a) (proj2 h))).
Qed.

Theorem all_numerical : numerical E.
Proof.
  intros G x y T wg. split.
  - intro h. destruct (VIsDefEq_isType wf wg h) as [u ht].
    split; [exact (expression_legal wf wg (ex_intro _ _ (VIsDefEq_refl_l h)))|].
    split; [exact (expression_legal wf wg (ex_intro _ _ (VIsDefEq_refl_r h)))|].
    exact (expression_legal wf wg (ex_intro _ _ ht)).
  - intros [a [b c]].
    pose proof (numerical_legal wg c) as t.
    pose proof (prop_self wf (sel 3) wg) as self.
    exact (VDF_proofIrrel t
      (prop_cast wf (sel 1) wg self t (numerical_legal wg a))
      (prop_cast wf (sel 1) wg self t (numerical_legal wg b))).
Qed.
End All.

Theorem numerical_exact E : VEnvWF E ->
  (numerical E <-> forall n, at_number E n).
Proof.
  intro wf. split; [|exact (all_numerical wf)].
  intros h n. exists prop. apply (proj2 (h [] _ _ _ I)).
  cbn [Legal projection length]. pose proof (strat_numeral_wf n).
  repeat split; try assumption; lia.
Qed.

Print Assumptions numerical_prop.
Print Assumptions numerical_legal.
Print Assumptions all_numerical.
Print Assumptions numerical_exact.

(** Context validity also reduces to legality of the telescope. *)
Fixpoint numerical_ctx E (G : list VExpr) :=
  match G with
  | [] => True
  | A :: D => numerical_ctx E D /\ Legal E 0 (length D) A
  end.

Corollary numerical_context E G : VEnvWF E -> numerical E ->
  (VCtxWF E 0 G <-> numerical_ctx E G).
Proof.
  intros wf eq. induction G as [|A D ih]; [reflexivity|].
  split.
  - intros [wg [u a]]. split; [now apply ih|].
    exact (expression_legal wf wg (ex_intro _ _ a)).
  - intros [g l]. apply ih in g. exact (strat_cons g (proj2 (eq _ _ _ prop g) (conj l (conj l I)))).
Qed.

Print Assumptions numerical_context.
