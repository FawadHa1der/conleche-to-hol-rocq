(** Infer a sort of a known type. This also identifies the exact
    inference relation implemented by [inferTypeRun] on typed terms. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas PatternConfluence.
From Joint Require Import NestRun StratDecLevel EquationsProof.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem inferTypeRun_sound {U G x A n B} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A -> inferTypeRun n G x = Some B ->
  VInferType venv_empty U vpat_empty G x B.
Proof.
  intros inj wg tx h.
  destruct (VInferType_exists (PatternParamsFor_empty inj) wg tx) as [C tc].
  destruct (inferTypeRun_complete tc) as [k hk].
  pose proof (inferTypeRun_mono h (Nat.le_max_l n k)) as eq.
  rewrite (hk _ (Nat.le_max_r n k)) in eq. injection eq as ->. exact tc.
Qed.

Definition inferSort (n : nat) (G : list VExpr) (x : VExpr) : option VLevel :=
  match inferTypeRun n G x with
  | Some T =>
    match headRun n T with
    | Some (VSort u) => Some u
    | _ => None
    end
  | None => None
  end.

Theorem inferSort_mono {n m G x u} :
  inferSort n G x = Some u -> n <= m -> inferSort m G x = Some u.
Proof.
  unfold inferSort. intros h le.
  destruct (inferTypeRun n G x) as [A|] eqn:ea; [|discriminate].
  destruct (headRun n A) as [p|] eqn:ep; [|discriminate].
  rewrite (inferTypeRun_mono ea le), (headRun_mono ep le). exact h.
Qed.

Theorem inferSort_complete {U G x u} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VHasType venv_empty U G x (VSort u) ->
  exists v k, vlevel_equiv v u /\ forall n, k <= n -> inferSort n G x = Some v.
Proof.
  intros inj wg tx. pose proof (PatternParamsFor_empty inj) as pp.
  destruct (VInferType_exists pp wg tx) as [Y ty].
  destruct (VIsDefEq_uniq_same VEnvWF_empty inj wg (VInferType_hasType pp wg ty) tx)
    as [l eq].
  destruct (VIsDefEq_reduce_sort pp wg eq) as [v [r ev]].
  destruct (inferTypeRun_complete ty) as [i hi].
  destruct (headRun_complete r (@VWHNF_sort venv_empty U vpat_empty G v)) as [j hj].
  exists v, (Nat.max i j). split; [exact ev|].
  intros n hn. unfold inferSort. now rewrite (hi n ltac:(lia)), (hj n ltac:(lia)).
Qed.

Theorem inferSort_sound {U G x u n v} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VHasType venv_empty U G x (VSort u) ->
  inferSort n G x = Some v -> vlevel_equiv v u.
Proof.
  intros inj wg tx h.
  destruct (inferSort_complete inj wg tx) as [w [k [e hk]]].
  pose proof (inferSort_mono h (Nat.le_max_l n k)) as eq.
  rewrite (hk _ (Nat.le_max_r n k)) in eq. injection eq as ->. exact e.
Qed.

Theorem inferSort_typing {U G x n v} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VExprWF venv_empty U G x ->
  inferSort n G x = Some v -> VHasType venv_empty U G x (VSort v).
Proof.
  intros inj wg [A tx] h. unfold inferSort in h.
  destruct (inferTypeRun n G x) as [Y|] eqn:ty; [|discriminate].
  destruct (headRun n Y) as [[i|u|c ls|f a|T b|T b]|] eqn:r; try discriminate.
  injection h as ->. apply (VInferTypeS_hasType (PatternParamsFor_empty inj) wg).
  exists Y. split; [exact (inferTypeRun_sound inj wg tx ty)|].
  exact (proj1 (headRun_sound r)).
Qed.

Theorem isProof_inferSort n G x :
  isProof n G x = match inferTypeRun n G x with
    | Some T => option_map (fun u => strat_levelb u VLZero) (inferSort n G T)
    | None => None
    end.
Proof.
  unfold isProof, inferSort. destruct (inferTypeRun n G x) as [T|]; [|reflexivity].
  destruct (inferTypeRun n G T) as [Y|]; [|reflexivity].
  destruct (headRun n Y) as [[]|]; reflexivity.
Qed.

Print Assumptions inferTypeRun_sound.
Print Assumptions inferSort_mono.
Print Assumptions inferSort_complete.
Print Assumptions inferSort_sound.
Print Assumptions inferSort_typing.
Print Assumptions isProof_inferSort.
