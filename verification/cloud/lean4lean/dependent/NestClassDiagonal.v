(** A concrete infinite diagonal, without variables, parameters or globals.

    Let I(A) be A -> A. Use ⊥, I(⊥), I(I(⊥)), ... as raw propositions.
    All strictly positive entries are proved. The equality test between
    any two of these proved propositions has a single denotation even
    in arbitrary ConLeche expression contexts. Nevertheless the redex
    inside the identity's annotation is typable only on the diagonal. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import StratChain ConstantTruth Injectivity SepBridge
  NestClassGuard NestClassBatch NestClassContext NestClassBlind.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.
Local Abbreviation prop := (VSort VLZero).
Local Abbreviation wg := (I : VCtxWF E 0 []).

Fixpoint stairs n :=
  match n with
  | 0 => strat_bottom
  | S k => repeat_type (stairs k)
  end.

Lemma stairs_prop n : VHasType E 0 [] (stairs n) prop.
Proof. induction n; [apply strat_bottom_typed|exact (taut_map IHn)]. Qed.

Lemma stairs_proved n : VHasType E 0 [] (identity_at (stairs n)) (stairs (S n)).
Proof. exact (identity_at_typed (stairs_prop n)). Qed.

Lemma stairs_sort n : ~ VIsDefEqU E 0 [] prop (stairs n).
Proof.
  intros eq. destruct n; exact (defeq_sort_forallE_inv empty_injectivity wg eq).
Qed.

Lemma stairs_base n : ~ VIsDefEqU E 0 [] (stairs 0) (stairs (S n)).
Proof.
  intro eq. destruct (@VIsDefEqU_forallE_inv E 0 [] prop (VBVar 0) (stairs n)
    (vlift (stairs n)) VEnvWF_empty empty_injectivity wg eq) as [[u h] _].
  exact (@stairs_sort n (ex_intro _ _ h)).
Qed.

Theorem stairs_exact n m : VIsDefEqU E 0 [] (stairs n) (stairs m) <-> n = m.
Proof.
  split; [|intros ->; exists prop; apply stairs_prop].
  revert m. induction n as [|n ih]; intros [|m] h.
  - reflexivity.
  - exfalso. exact (@stairs_base m h).
  - exfalso. exact (@stairs_base n (VIsDefEqU_symm h)).
  - destruct (@VIsDefEqU_forallE_inv E 0 [] (stairs n) (vlift (stairs n))
      (stairs m) (vlift (stairs m)) VEnvWF_empty empty_injectivity wg h) as [[u eq] _].
    f_equal. exact (ih m (ex_intro _ _ eq)).
Qed.

Definition singletonClaim n := [claim [] prop (stairs (S n))].
Definition diagonal n m := batch (singletonClaim n) (singletonClaim m).

Lemma singleton_valid n : Forall (valid_claim 0) (singletonClaim n).
Proof.
  constructor; [exact (conj wg (stairs_prop (S n)))|constructor].
Qed.

Theorem singleton_agrees n m :
  Forall2 (agrees E 0) (singletonClaim n) (singletonClaim m) <-> n = m.
Proof.
  split; [|intros ->; apply valid_self, singleton_valid].
  intro h. inversion h as [|l r ls rs ok _]; subst.
  destruct ok as [_ [_ eq]].
  exact (Nat.succ_inj n m (proj1 (stairs_exact (S n) (S m)) (ex_intro _ _ eq))).
Qed.

Theorem diagonal_exact n m : VExprWF E 0 [] (diagonal n m) <-> n = m.
Proof. exact (iff_trans (@batch_some E VEP_empty 0 _ _) (singleton_agrees n m)). Qed.

Theorem diagonal_fixed n m :
  VHasType E 0 [] (diagonal n m) fixed_type <-> n = m.
Proof. exact (iff_trans (@batch_exact E VEP_empty 0 _ _) (singleton_agrees n m)). Qed.

Definition ContextEqual (x y : Expr) :=
  forall (V : Type) (ST : SetTheory V)
    (cval : Name -> (Name -> nat) -> V) (D : Env) (phi : Name -> nat) t u,
    Plug x y t u -> @SameObs V ST cval D phi t u.

Theorem diagonal_semantics n m :
  ContextEqual (toCon (diagonal n m)) (toCon fixed_proof).
Proof.
  intros V ST cval D phi t u.
  exact (@batch_context V ST cval D phi 0 _ _ t u (singleton_valid n) (singleton_valid m)).
Qed.

(** A predicate invariant under all those observations cannot be an
    exact recognizer of the raw judgment. This does not assume the
    existence of any particular instance of SetTheory. *)
Theorem no_semantic_typecheck :
  ~ exists accepts : Expr -> Prop,
    (forall x y, ContextEqual x y -> accepts x -> accepts y) /\
    (forall e, accepts (toCon e) <-> VExprWF E 0 [] e).
Proof.
  intros [check [inv spec]].
  assert (same : ContextEqual (toCon fixed_proof) (toCon (diagonal 0 1))).
  { intros V ST cval D phi t u pl.
    destruct (@diagonal_semantics 0 1 V ST cval D phi u t (plug_sym pl)) as [a b c].
    constructor; intros; [symmetry; apply a|symmetry; apply b|symmetry; apply c]. }
  assert (good : check (toCon fixed_proof)).
  { apply spec. exists fixed_type. exact (proj2 (fixed_true E 0)). }
  pose proof (proj1 (diagonal_exact 0 1) (proj1 (spec _) (inv _ _ same good))).
  discriminate.
Qed.

Print Assumptions stairs_exact.
Print Assumptions diagonal_exact.
Print Assumptions diagonal_fixed.
Print Assumptions diagonal_semantics.
Print Assumptions no_semantic_typecheck.
