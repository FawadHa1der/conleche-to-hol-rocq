(** A unary, Kripke interpretation for finite normalization.
    Arrow arguments must stay computable at every future prefix.
    The result tested at each world is local. This asymmetry permits
    an ordinary strictly positive definition of the universe codes. *)
From Stdlib Require Export List Arith.PeanoNat micromega.Lia.
From LeanPort Require Export SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Export NestNeutral StrengthNorm StrengthNormLemmas
  StrengthNormHeads StratChain StratUnique StratCodom.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Candidate := VExpr -> Prop.
Definition CandEq (R S : Candidate) := forall x, R x <-> S x.
Definition Shift (D : list VExpr) := vliftN (length D) 0.
Definition under (D : list VExpr) := vliftN (length D) 1.
Definition height U := vlevel_eval (repeat 1 U).
Definition Fin U G x := exists n, Norm U G x n.
Definition FinNe U G x := exists n, NormNeutral U G x n.
Definition has U := VHasType venv_empty U.
Definition wf := VCtxWF venv_empty.
Definition steps U := VWHRedS venv_empty U vpat_empty.
Definition KArg U G (R : list VExpr -> Candidate) x :=
  forall D, wf U (D ++ G) -> R D (Shift D x).
Definition Arr U G A R (F : VExpr -> Candidate) f :=
  Fin U G f /\ forall x, has U G x A -> KArg U G R x -> F x (VApp f x).

Inductive Good (U : nat) (tab : nat -> list VExpr -> Candidate) :
    list VExpr -> VExpr -> nat -> Candidate -> Prop :=
| gd_neutral G A e k T :
    steps U G A e -> Neutral e -> Fin U G A -> CandEq T (Fin U G) ->
    Good U tab G A k T
| gd_sort G A u T :
    steps U G A (VSort u) -> Fin U G A -> CandEq T (tab (height U u) G) ->
    Good U tab G A (S (height U u)) T
| gd_prop G P A B T :
    steps U G P (VForallE A B) -> Fin U G P -> CandEq T (Fin U G) ->
    Good U tab G P 0 T
| gd_pi G P A B i j R F T :
    steps U G P (VForallE A B) -> Fin U G P ->
    (exists u, has U G A (VSort u) /\ height U u = i) ->
    (exists v, has U (A :: G) B (VSort v) /\ height U v = S j) ->
    (forall D, wf U (D ++ G) -> Good U tab (D ++ G) (Shift D A) i (R D)) ->
    (forall x, has U G x A -> KArg U G R x ->
      Good U tab G (vinst0 B x) (S j) (F x)) ->
    CandEq T (Arr U G A R F) ->
    Good U tab G P (Nat.max i (S j)) T.

Definition levelCode U tab i G A := exists R, Good U tab G A i R.
Fixpoint stack U k : nat -> list VExpr -> Candidate :=
  match k with
  | 0 => fun _ _ _ => False
  | S n => fun i => if i =? n then levelCode U (stack U n) n else stack U n i
  end.
Definition levelAt U i := levelCode U (stack U i) i.
Definition Dec U := Good U (levelAt U).
Definition Val U G A x := forall u R, has U G A (VSort u) -> Dec U G A (height U u) R -> R x.
Definition Member U G A x := forall D, wf U (D ++ G) ->
  Val U (D ++ G) (Shift D A) (Shift D x).

Print Assumptions Good_ind.
Print Assumptions stack.
Print Assumptions Dec.
Print Assumptions Member.
