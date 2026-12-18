(** The always-true and always-false embeddings, and an embedding
    into proofs of tautologies, in the actual con-leche semantics. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import StratChain Classifier ConstantTruth AllProofs
  SepSetModel SepBridge SepBridgeJudgments ProductBoundary Propagation
  UniverseBridge.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.

Section One.
Context {V : Type} {ST : SetTheory V}.
Definition bit_value (b : bool) : V := if b then unitSet else empty.

Lemma taut_value {U G P ls rho} :
  VCtxWF E U G -> VHasType E U G P (VSort VLZero) -> modelVal ls G rho ->
  modelEval ls rho (taut P) = unitSet.
Proof.
  intros wg ty env.
  exact (eq_unitSet_of_mem_univ_zero
    (proj2 (modelEq_sound wg (taut_map ty) env))
    (proj2 (modelEq_sound wg (taut_typed ty) env))).
Qed.

Lemma cover_value {U G P ls rho} b :
  VCtxWF E U G -> VHasType E U G P (VSort VLZero) -> modelVal ls G rho ->
  modelEval ls rho (cover b P) = bit_value b.
Proof.
  intros wg ty env. destruct b; [exact (taut_value wg ty env)|].
  change (piV (modelEval ls rho (taut P))
    (fun z => modelEval ls (modelPush z rho) strat_bottom) = empty).
  eapply empty_fibre.
  - exact (proj2 (modelEq_sound wg (taut_typed ty) env)).
  - exact (model_reads (bottom_value _ _)).
Qed.

Lemma encode_value {U G T x} b ls (rho : nat -> V) :
  VCtxWF E U G -> VHasType E U G x T ->
  modelEval ls rho (encode b G T x) = bit_value b.
Proof.
  intros wg ty. exact (@cover_value U [] _ ls rho b I
    (proj2 (classify_self U G T x) (conj wg ty)) (mv_nil _ _)).
Qed.

Lemma certificate_value {U G T x} ls (rho : nat -> V) :
  VCtxWF E U G -> VHasType E U G x T ->
  modelEval ls rho (certificate G T x) = pt.
Proof.
  intros wg ty.
  exact (eq_pt_of_mem_univ_zero
    (proj2 (@modelEq_sound V ST ls U [] _ _ _ I
      (proj2 (encode_type true U G T x) (conj wg ty)) rho (mv_nil _ _)))
    (proj2 (@modelEq_sound V ST ls U [] _ _ _ I
      (encode_proved wg ty) rho (mv_nil _ _)))).
Qed.

Variable cval : Name -> (Name -> nat) -> V.
Variable D : Env.
Variable phi : Name -> nat.
Variable rho : nat -> V.

Theorem con_encode {U G T x} b :
  VCtxWF E U G -> VHasType E U G x T ->
  Denotes cval D phi rho (toCon (encode b G T x)) (bit_value b).
Proof.
  intros wg ty.
  destruct (@transfer_typed V ST cval D phi U [] _ _ rho I
    (proj2 (encode_type b U G T x) (conj wg ty)) (mv_nil _ _)) as [e w].
  rewrite <- (encode_value b (vector phi U) rho wg ty), <- e.
  apply Denotes_of_WellDenoted; exact w.
Qed.

Theorem con_certificate {U G T x} :
  VCtxWF E U G -> VHasType E U G x T ->
  Denotes cval D phi rho (toCon (certificate G T x)) pt.
Proof.
  intros wg ty.
  destruct (@transfer_typed V ST cval D phi U [] _ _ rho I
    (encode_proved wg ty) (mv_nil _ _)) as [e w].
  rewrite <- (certificate_value (vector phi U) rho wg ty).
  change (Denotes cval D phi rho (toCon (taut_proof (classify G T x)))
    (modelEval (vector phi U) rho (taut_proof (classify G T x)))).
  rewrite <- e. apply Denotes_of_WellDenoted; exact w.
Qed.
End One.

Print Assumptions taut_value.
Print Assumptions cover_value.
Print Assumptions encode_value.
Print Assumptions certificate_value.
Print Assumptions con_encode.
Print Assumptions con_certificate.
