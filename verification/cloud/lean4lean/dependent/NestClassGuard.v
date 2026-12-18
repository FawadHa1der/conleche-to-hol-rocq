(** Put a conversion test into an argument erased by one beta step.
    The reduct is freely chosen. A raw type check of the redex, at any
    type at all, reconstructs the equation and the very same type for the
    reduct. In particular no prior well-formedness is needed for either
    classifier in the application below. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratChain Classifier Injectivity NestClassPure.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition repeat_type P := VForallE P (vlift P).
Definition identity_at P := VLam P (VBVar 0).
Definition guard P Q z := VApp (VLam (repeat_type Q) (vlift z)) (identity_at P).

Lemma identity_at_typed {E U G P u} :
  VHasType E U G P (VSort u) -> VHasType E U G (identity_at P) (repeat_type P).
Proof. intro h. exact (VHasType_lam h (VHasType_bvar E U (VLookupZero P G))). Qed.

Lemma guard_beta {E U G P Q z T} :
  VEnvWF E -> SortedEq E U G P Q -> VHasType E U G z T ->
  VIsDefEq E U G (guard P Q z) z T.
Proof.
  intros wf [u eq] hz.
  pose proof (VDF_forallEDF eq (VIsDefEq_weak P (VEnvWF_closed wf) eq)) as same.
  pose proof (VDF_defeqDF same (identity_at_typed (VIsDefEq_refl_l eq))) as ha.
  pose proof (VDF_beta (VIsDefEq_weak (repeat_type Q) (VEnvWF_closed wf) hz) ha) as beta.
  unfold vinst0, vlift in beta. now rewrite !vinst_vliftN_one in beta.
Qed.

Lemma guard_inv {E U G P Q z T} :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  VHasType E U G (guard P Q z) T ->
  SortedEq E U G P Q /\ VIsDefEq E U G (guard P Q z) z T.
Proof.
  intros wf inj wg ht.
  destruct (VHasType_app_inv wf wg ht) as [A [B [hf ha]]].
  destruct (VHasType_lam_inv wf wg hf) as [[u hq] [D hz]].
  pose proof (VIsDefEq_uniqU wf inj wg hf (VHasType_lam hq hz)) as funEq.
  destruct (VIsDefEqU_forallE_inv wf inj wg funEq) as [[v dom] _].
  pose proof (VDF_defeqDF dom ha) as arg.
  split.
  - destruct (VHasType_lam_inv wf wg ha) as [[w hp] _].
    pose proof (VIsDefEq_uniqU wf inj wg (identity_at_typed hp) arg) as eq.
    exact (proj1 (VIsDefEqU_forallE_inv wf inj wg eq)).
  - pose proof (VDF_beta hz arg) as beta.
    unfold vinst0, vlift in beta. rewrite vinst_vliftN_one in beta.
    exact (VIsDefEqU_of_l wf inj wg (ex_intro _ _ beta) ht).
Qed.

Theorem guard_exact {E U G P Q z T} :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  (VHasType E U G (guard P Q z) T <->
   SortedEq E U G P Q /\ VHasType E U G z T).
Proof.
  intros wf inj wg. split.
  - intro ht. destruct (guard_inv wf inj wg ht) as [eq ez].
    exact (conj eq (VIsDefEq_refl_r ez)).
  - intros [eq hz]. exact (VIsDefEq_refl_l (guard_beta wf eq hz)).
Qed.

Definition test G T x y := guard (classify G T x) (classify G T y) strat_bottom.

Section Pure.
Context {E : VEnv} (p : VEnvPureWF E).
Let wf := VEnvPureWF_wf p.
Let inj := pure_injectivity p.

Theorem guard_classify U G H T S x y z A :
  VHasType E U [] (guard (classify G T x) (classify H S y) z) A <->
  (VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T) /\
  VHasType E U [] z A.
Proof.
  rewrite (@guard_exact E U [] _ _ _ _ wf inj I).
  rewrite <- (@classify_pure_mixed E p U G H T S x y).
  split.
  - intros [[u eq] hz]. exact (conj (ex_intro _ _ eq) hz).
  - intros [eq hz]. exact (conj (ex_intro _ VLZero (classify_prop p eq)) hz).
Qed.

Theorem test_exact U G T x y A :
  VHasType E U [] (test G T x y) A <->
  (VCtxWF E U G /\ VIsDefEq E U G x y T) /\ VHasType E U [] strat_bottom A.
Proof.
  unfold test. rewrite guard_classify, <- (@classify_pure_heterogeneous E p U G G T T x y).
  rewrite (@classify_pure E p U G T x y). reflexivity.
Qed.

Theorem test_prop U G T x y :
  VHasType E U [] (test G T x y) (VSort VLZero) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof. rewrite test_exact. split; [apply proj1|intro h; now split; [|apply strat_bottom_typed]]. Qed.

Theorem test_some U G T x y :
  VExprWF E U [] (test G T x y) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof.
  split.
  - intros [A h]. apply test_exact in h. exact (proj1 h).
  - intro h. exists (VSort VLZero). now apply test_prop.
Qed.

Theorem test_isType U G T x y :
  VIsType E U [] (test G T x y) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof.
  split.
  - intros [u h]. apply test_some. now exists (VSort u).
  - intro h. exists VLZero. now apply test_prop.
Qed.
End Pure.

Print Assumptions guard_inv.
Print Assumptions guard_exact.
Print Assumptions guard_classify.
Print Assumptions test_prop.
Print Assumptions test_some.
Print Assumptions test_isType.
