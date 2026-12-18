(** Finite comparison trees. No constructor assumes strengthening, and
    the application constructor can only advance from a variable spine. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Compare (U : nat) : list VExpr -> VExpr -> VExpr -> Prop :=
| c_proof G x y P :
    VHasType venv_empty U G P (VSort VLZero) ->
    VHasType venv_empty U G x P -> VHasType venv_empty U G y P ->
    Compare U G x y
| c_wh G x y p q :
    VWHRedS venv_empty U vpat_empty G x p ->
    VWHRedS venv_empty U vpat_empty G y q ->
    Compare U G p q -> Compare U G x y
| c_sort G u v :
    vlevel_equiv u v -> Compare U G (VSort u) (VSort v)
| c_pi G A B C D :
    VIsDefEqU venv_empty U G A C -> VIsDefEqU venv_empty U (A :: G) B D ->
    Compare U G A C -> Compare U (A :: G) B D ->
    Compare U G (VForallE A B) (VForallE C D)
| c_lam G A B C D :
    Compare U G A C -> Compare U (A :: G) B D ->
    Compare U G (VLam A B) (VLam C D)
| c_eta_l G A b y :
    Compare U (A :: G) b (VApp (vlift y) (VBVar 0)) ->
    Compare U G (VLam A b) y
| c_eta_r G x A b :
    Compare U (A :: G) (VApp (vlift x) (VBVar 0)) b ->
    Compare U G x (VLam A b)
| c_ctx G x y D :
    VCtxWF venv_empty U (D ++ G) ->
    CompareNeutral U (D ++ G) (vliftN (length D) 0 x) (vliftN (length D) 0 y) ->
    Compare U G x y
with CompareNeutral (U : nat) : list VExpr -> VExpr -> VExpr -> Prop :=
| c_var G i : CompareNeutral U G (VBVar i) (VBVar i)
| c_app G f g a b :
    CompareNeutral U G f g -> Compare U G a b ->
    CompareNeutral U G (VApp f a) (VApp g b).

Scheme Compare_ind2 := Induction for Compare Sort Prop
  with CompareNeutral_ind2 := Induction for CompareNeutral Sort Prop.
Combined Scheme Compare_mutind from Compare_ind2, CompareNeutral_ind2.

Print Assumptions Compare_mutind.
