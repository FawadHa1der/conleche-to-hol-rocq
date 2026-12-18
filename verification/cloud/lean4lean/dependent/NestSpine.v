(** The inversion target compares each argument by LeanPort conversion,
    at a type recovered by inverting the corresponding application. *)
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import NestNeutral StratChain.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive SpineEq (U : nat) (G : list VExpr) : VExpr -> VExpr -> Prop :=
| spine_var i : SpineEq U G (VBVar i) (VBVar i)
| spine_app f g a b : SpineEq U G f g -> VIsDefEqU venv_empty U G a b ->
    SpineEq U G (VApp f a) (VApp g b).

Definition SpineInversion := forall U G x y A u,
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  ~ vlevel_equiv u VLZero ->
  VIsDefEqU venv_empty U G x y ->
  Neutral x -> Neutral y -> SpineEq U G x y.

Definition BaseSpineInversion := forall U G x y A u,
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  ~ vlevel_equiv u VLZero ->
  VIsDefEqU venv_empty U G x y ->
  Neutral x -> Neutral y ->
  ((exists l, A = VSort l) \/ Neutral A) ->
  SpineEq U G x y.

Print Assumptions BaseSpineInversion.
