(** Reconstruction of typing across a cut. The [conversion] premise is
    restricted to endpoints *already* typed at a common type in the
    smaller context. No typing after a cut is assumed in the conclusion.

    The only recursive use of conversion in the typing algorithm concerns
    pairs of types at a common sort, when checking an argument, a lambda
    annotation or a product operand. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import StratChain StratUnique StratEndpoints
  StrengthReduction StratReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.

Definition DownAt : Prop := forall U n k G H x y T,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VHasType E U G x T -> VHasType E U G y T ->
  VIsDefEqU E U H (vliftN n k x) (vliftN n k y) ->
  VIsDefEqU E U G x y.

Definition DownTypes : Prop := forall U n k G H A B u,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VHasType E U G A (VSort u) -> VHasType E U G B (VSort u) ->
  SortedEq E U H (vliftN n k A) (vliftN n k B) ->
  SortedEq E U G A B.

(** Exposing a function type only needs the shape of a product on the
    right. No lowering of its domain or body is presupposed. *)
Definition ExposeProduct : Prop := forall U n k G H X A B,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VIsType E U G X ->
  SortedEq E U H (vliftN n k X) (VForallE A B) ->
  exists C D, SortedEq E U G X (VForallE C D).

Lemma lookup_cut n k G H i T :
  VCtxLiftN n k G H -> VLookup H (vliftVar n i k) T ->
  exists R, VLookup G i R.
Proof.
  intros w lk. rewrite <- vlift_var_consN_skipN in lk.
  destruct (VLookup_weakU_inv (proj1 (VCtxLiftN_iff_VCtxLift' n k G H) w) lk)
    as [R [_ r]]. now exists R.
Qed.

Section Reconstruction.
Variable pi_inv : SortedPiCancellation E.

Lemma align_type {U G x T R} :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G x R ->
  SortedEq E U G T R.
Proof. exact (@strat_unique _ _ _ _ _ _ VEnvWF_empty strat_empty_sorts pi_inv). Qed.

Lemma align_eq {U G x y T} :
  VCtxWF E U G -> VHasType E U G x T -> VIsDefEqU E U G x y ->
  VIsDefEq E U G x y T.
Proof.
  intros wg tx [R eq].
  exact (strat_retype VEnvWF_empty strat_empty_sorts pi_inv wg tx eq).
Qed.

Lemma down_at_types : DownAt -> DownTypes.
Proof.
  intros down U n k G H A B u wg wh w a b [s eq].
  exists u. exact (align_eq wg a (down _ _ _ _ _ _ _ _ wg wh w a b (ex_intro _ _ eq))).
Qed.

Variable down : DownTypes.

Lemma down_types_any {U n k G H A B} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VIsType E U G A -> VIsType E U G B ->
  SortedEq E U H (vliftN n k A) (vliftN n k B) ->
  SortedEq E U G A B.
Proof.
  intros wg wh w [u a] [v b] [s eq].
  pose proof (VEnvWF_closed VEnvWF_empty) as cl.
  pose proof (VIsDefEq_weakN cl a w) as la.
  pose proof (VIsDefEq_weakN cl b w) as lb.
  pose proof (strat_empty_sort_unique wh lb
    (VIsDefEq_refl_r (strat_empty_sort_retype wh la eq))) as levels.
  pose proof (VDF_defeqDF
    (@VDF_sortDF E U G v u (VIsDefEq_sort_r VEnvWF_empty wg b)
      (VIsDefEq_sort_r VEnvWF_empty wg a) levels) b) as b'.
  exact (@down _ _ _ _ _ _ _ _ wg wh w a b' (ex_intro _ _ eq)).
Qed.

Lemma down_check {U n k G H x T} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U G x -> VIsType E U G T ->
  VHasType E U H (vliftN n k x) (vliftN n k T) ->
  VHasType E U G x T.
Proof.
  intros wg wh w [R tx] ty ht.
  pose proof (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) tx w) as lt.
  destruct (down_types_any wg wh w (VIsDefEq_isType VEnvWF_empty wg tx)
    ty (align_type wh lt ht)) as [s eq].
  exact (VDF_defeqDF eq tx).
Qed.

Lemma down_sort {U n k G H x u} :
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN n k G H ->
  VExprWF E U G x -> VHasType E U H (vliftN n k x) (VSort u) ->
  VHasType E U G x (VSort u).
Proof.
  intros wg wh w tx ht.
  exact (down_check (T := VSort u) wg wh w tx
    (ex_intro _ (VLSucc u) (VHasType_sort E U G u (VIsDefEq_sort_r VEnvWF_empty wh ht))) ht).
Qed.
End Reconstruction.

Print Assumptions down_at_types.
Print Assumptions down_types_any.
Print Assumptions down_check.
Print Assumptions down_sort.
