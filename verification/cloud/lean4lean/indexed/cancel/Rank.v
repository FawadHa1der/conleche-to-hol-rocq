(** The translation to empty need not reflect equality of arbitrary
    types. It does reflect sort labels exactly. This permits unbounded
    composition of sorted equalities before proving cancellation. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence StrongTyping.
From Joint Require Import StratUnique StratChain StrengthClosed StratReduction
  Interpret SepCancel WeakHead.
From Reach Require Import Positive.
From Reach Require Pull Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma unique U G A u v : VCtxWF model U G ->
  VHasType model U G A (VSort u) -> VHasType model U G A (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros wg h k.
  exact (@strat_empty_sort_unique U _ (interpret Pull.images A) u v
    (Pull.contexts wg) (Pull.translate h) (Pull.translate k)).
Qed.

Lemma align U G A B u v : VCtxWF model U G ->
  VHasType model U G A (VSort u) -> VIsDefEq model U G A B (VSort v) ->
  VIsDefEq model U G A B (VSort u).
Proof.
  intros wg ha eq.
  exact (VDF_defeqDF
    (@VDF_sortDF model U G v u (VIsDefEq_sort_r Retract.wf wg eq)
       (VIsDefEq_sort_r Retract.wf wg ha)
       (unique wg (VIsDefEq_refl_l eq) ha)) eq).
Qed.

Theorem compose U G A B C : VCtxWF model U G ->
  SortedEq model U G A B -> SortedEq model U G B C -> SortedEq model U G A C.
Proof.
  intros wg [u h] [v k]. exists u.
  exact (VDF_trans h (align wg (VIsDefEq_refl_r h) k)).
Qed.

Theorem contract U G A B : VCtxWF model U G ->
  cast_path model U G A B -> SortedEq model U G A B.
Proof.
  intros wg path. induction path.
  - exists u. exact H.
  - exact (compose wg IHpath1 IHpath2).
Qed.

Lemma pure_result U G x y :
  Forall constant_free G -> constant_free x -> constant_free y ->
  SortedEq venv_empty U (map (interpret Pull.images) G)
    (interpret Pull.images x) (interpret Pull.images y) ->
  SortedEq model U G x y.
Proof.
  intros hg hx hy [u h]. exists u.
  rewrite (interpret_ctx_free _ hg),(interpret_free _ hx),(interpret_free _ hy) in h.
  exact (VEnvOrdered_preserve_VIsDefEq Pull.extends h).
Qed.

Theorem components U G A B C D :
  VCtxWF model U G ->
  SortedEq model U G (VForallE A B) (VForallE C D) ->
  (Forall constant_free G -> constant_free A -> constant_free C ->
   SortedEq model U G A C) /\
  (Forall constant_free (A::G) -> constant_free B -> constant_free D ->
   SortedEq model U (A::G) B D).
Proof.
  intros wg [u h].
  destruct (@empty_sorted_pi U _ (interpret Pull.images A) (interpret Pull.images B)
    (interpret Pull.images C) (interpret Pull.images D)
    (Pull.contexts wg) (ex_intro _ u (Pull.translate h))) as [dom cod].
  split; intros hg hx hy; apply (pure_result hg hx hy); assumption.
Qed.

Print Assumptions unique.
Print Assumptions align.
Print Assumptions compose.
Print Assumptions contract.
Print Assumptions pure_result.
Print Assumptions components.
