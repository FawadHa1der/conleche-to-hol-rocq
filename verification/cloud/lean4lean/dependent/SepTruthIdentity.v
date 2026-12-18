(** Definitional uniqueness of the closed polymorphic identity at every
    level, including Prop and open universe expressions. At positive
    levels the two-variable context admits only one possible neutral
    inhabitant of the fresh type. At rank zero use proof irrelevance.
    Neither case appeals to a semantic model of sets. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
From Joint Require Import SepCancel StratChain StratWhnf EmptyKernel Subject
  NestNeutral StratDecLevel ReadBinders.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition idType u := VForallE (VSort u) (VForallE (VBVar 0) (VBVar 1)).
Definition idTerm u := VLam (VSort u) (VLam (VBVar 0) (VBVar 0)).
Definition idWorld u := [VBVar 0; VSort u].

Lemma idType_variable U u :
  VHasType E U (idWorld u) (VBVar 1) (VSort u).
Proof. exact (VDF_bvar (VLookupSucc (VBVar 0) (VLookupZero (VSort u) []))). Qed.

Lemma idTerm_variable U u :
  VHasType E U (idWorld u) (VBVar 0) (VBVar 1).
Proof. exact (VDF_bvar (VLookupZero (VBVar 0) [VSort u])). Qed.

Lemma idWorld_wf U u :
  vlevel_wf U u -> VCtxWF E U (idWorld u).
Proof.
  intros hu. split.
  - split; [exact I|]. exists (VLSucc u). exact (VHasType_sort E U [] u hu).
  - exists u. exact (VDF_bvar (VLookupZero (VSort u) [])).
Qed.

Lemma idType_mismatch {U u} :
  VCtxWF E U (idWorld u) ->
  ~ SortedEq E U (idWorld u) (VBVar 1) (VSort u).
Proof.
  intros wg h. exact (proj1 (empty_neutral_disjoint wg (neu_var 1) h) _ eq_refl).
Qed.

Lemma idWorld_neutral {U u x} :
  VCtxWF E U (idWorld u) -> Neutral x ->
  forall T, VHasType E U (idWorld u) x T ->
    (x = VBVar 0 /\ SortedEq E U (idWorld u) (VBVar 1) T) \/
    (x = VBVar 1 /\ SortedEq E U (idWorld u) (VSort u) T).
Proof.
  intros wg H. induction H as [i|f a n ih]; intros T t.
  - destruct (VHasType_bvar_inv VEnvWF_empty wg t) as [A l].
    inversion l; subst.
    + left. split; [reflexivity|]. exact (empty_unique wg (idTerm_variable U u) t).
    + match goal with k : VLookup [_] _ _ |- _ => inversion k; subst end.
      * right. split; [reflexivity|]. exact (empty_unique wg (idType_variable U u) t).
      * match goal with k : VLookup [] _ _ |- _ => inversion k end.
  - destruct (VHasType_app_inv VEnvWF_empty wg t) as [A [B [tf _]]].
    exfalso. destruct (ih _ tf) as [[_ h]|[_ [v h]]].
    + exact (proj2 (empty_neutral_disjoint wg (neu_var 1) h) _ _ eq_refl).
    + exact (@empty_sort_forallE_inv U (idWorld u) u A B wg (ex_intro _ _ h)).
Qed.

Lemma idWorld_canonicity {U u x} :
  vlevel_wf U u ->
  VHasType E U (idWorld u) x (VBVar 1) ->
  VIsDefEq E U (idWorld u) x (VBVar 0) (VBVar 1).
Proof.
  intros hu tx. pose proof (@idWorld_wf U u hu) as wg.
  destruct (strat_level_dec u VLZero) as [zero|pos].
  - exact (VDF_proofIrrel
      (VDF_defeqDF (@VDF_sortDF E U (idWorld u) u VLZero hu I zero)
        (idType_variable U u)) tx (idTerm_variable U u)).
  - destruct (strat_positive_computes wg tx (idType_variable U u) pos)
      as [y [r [_ h]]].
    pose proof (subject_wh_star empty_sorted_pi wg r tx) as eq.
    pose proof (VIsDefEq_refl_r eq) as ty.
    destruct h as [[l ->]|[[A [B ->]]|[[A [b ->]]|n]]].
    + pose proof (empty_unique wg ty
        (VHasType_sort E U _ l (VIsDefEq_sort_inv_l ty))) as wrong.
      exfalso. exact (proj1 (empty_neutral_disjoint wg (neu_var 1) wrong) _ eq_refl).
    + destruct (VHasType_forallE_inv VEnvWF_empty ty) as [[s a] [t b]].
      pose proof (empty_unique wg ty (VHasType_forallE a b)) as wrong.
      exfalso. exact (proj1 (empty_neutral_disjoint wg (neu_var 1) wrong) _ eq_refl).
    + destruct (VHasType_lam_inv VEnvWF_empty wg ty) as [[s a] [B c]].
      pose proof (empty_unique wg ty (VHasType_lam a c)) as wrong.
      exfalso. exact (proj2 (empty_neutral_disjoint wg (neu_var 1) wrong) _ _ eq_refl).
    + destruct (idWorld_neutral wg n ty) as [[-> _]|[_ wrong]].
      * exact eq.
      * exfalso. exact (idType_mismatch wg (sorted_sym wrong)).
Qed.

Theorem closed_identity {U u e} :
  VHasType E U [] e (idType u) ->
  VIsDefEq E U [] e (idTerm u) (idType u).
Proof.
  intros h. destruct (@VIsDefEq_isType E U [] _ _ _ VEnvWF_empty I h)
    as [v p].
  destruct (VHasType_forallE_inv VEnvWF_empty p) as [[w a] _].
  pose proof (VIsDefEq_sort_inv_l a) as hu.
  pose proof (eta_typed h) as e1. pose proof (eta_typed e1) as e2.
  pose proof (@idWorld_canonicity U u _ hu e2) as eq.
  eapply VDF_trans; [exact (VDF_symm (VDF_eta h))|].
  apply (VDF_lamDF a).
  eapply VDF_trans; [exact (VDF_symm (VDF_eta e1))|].
  exact (VDF_lamDF (VDF_bvar (VLookupZero (VSort u) [])) eq).
Qed.

Print Assumptions idWorld_canonicity.
Print Assumptions closed_identity.
