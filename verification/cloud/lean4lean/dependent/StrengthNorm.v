(** Hereditary weak-head normalization up to proof irrelevance.
    Witnesses are untyped except at erased leaves. A neutral spine has
    depth at least one but appending more depth-zero arguments does not
    increase this bound. This matters when comparing lambda and neutral. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence.
From Joint Require Import NestNeutral NestSpine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Norm (U : nat) : list VExpr -> VExpr -> nat -> Prop :=
| n_proof G x P n :
    VHasType venv_empty U G P (VSort VLZero) ->
    VHasType venv_empty U G x P ->
    Norm U G x n
| n_wh G x p n :
    VWHRedS venv_empty U vpat_empty G x p ->
    View U G p n ->
    Norm U G x n
with View (U : nat) : list VExpr -> VExpr -> nat -> Prop :=
| n_sort G u n : View U G (VSort u) n
| n_pi G A B n :
    Norm U G A n -> Norm U (A :: G) B n -> View U G (VForallE A B) (S n)
| n_lam G A b n :
    Norm U G A n -> Norm U (A :: G) b n -> View U G (VLam A b) (S n)
| n_var G i n : View U G (VBVar i) n
| n_neu G x n : NormNeutral U G x n -> View U G x (S n)
with NormNeutral (U : nat) : list VExpr -> VExpr -> nat -> Prop :=
| n_head G i n : NormNeutral U G (VBVar i) n
| n_app G f a n :
    NormNeutral U G f n -> Norm U G a n -> NormNeutral U G (VApp f a) n.

Scheme Norm_ind3 := Induction for Norm Sort Prop
  with View_ind3 := Induction for View Sort Prop
  with NormNeutral_ind3 := Induction for NormNeutral Sort Prop.
Combined Scheme Norm_mutind from Norm_ind3, View_ind3, NormNeutral_ind3.

Definition FiniteNormalization : Prop :=
  forall U G x, VCtxWF venv_empty U G -> VExprWF venv_empty U G x ->
    exists n, Norm U G x n.

Definition ContextSpineInversion : Prop :=
  forall U G x y A u, VCtxWF venv_empty U G ->
    VHasType venv_empty U G x A -> VHasType venv_empty U G A (VSort u) ->
    ~ vlevel_equiv u VLZero -> VIsDefEqU venv_empty U G x y ->
    Neutral x -> Neutral y ->
    exists D, VCtxWF venv_empty U (D ++ G) /\
      SpineEq U (D ++ G) (vliftN (length D) 0 x) (vliftN (length D) 0 y).

Print Assumptions Norm_mutind.
