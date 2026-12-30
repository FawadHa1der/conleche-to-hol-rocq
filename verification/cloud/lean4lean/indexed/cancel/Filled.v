(** A polymorphic inhabitant of every type is sufficient for the fourth
    injectivity field. This is a statement about an object-level signature.
    The proof uses no added metatheoretic axiom. In particular, it does
    not supply any inhabitant in the original empty environment. *)
From Stdlib Require Export List.
From LeanPort Require Export Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence.
From Joint Require Export StrengthReduction StrengthClosed StratChain StratReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition omega := Build_VConstant 1 (bottom_at (VLParam 0)).

Lemma omega_at E c U u :
  venv_constants E c = Some omega -> vlevel_wf U u ->
  VHasType E U [] (VConst c [u]) (bottom_at u).
Proof.
  intros k w. exact (@VHasType_const E U [] c omega [u] k
    (Forall_cons u w (Forall_nil _)) eq_refl).
Qed.

Lemma remove_oldest G a T : VCtxClosed G ->
  VCtxInstN [] a T (length G) (G ++ [T]) G.
Proof.
  induction G as [|A G ih]; intro cg.
  - exact (VCtxInstN_zero [] a T).
  - pose proof (@VCtxInstN_succ [] a T (length G) (G ++ [T]) G A (ih (proj1 cg))) as step.
    rewrite (@vclosedN_vinst_eq A a (length G) (proj2 cg)) in step. exact step.
Qed.

Definition filled E := forall U u, vlevel_wf U u ->
  exists a, VHasType E U [] a (bottom_at u).

Lemma filled_oldest E : VEnvClosed E -> filled E -> oldest_bottom_conservative E.
Proof.
  intros cl fill U u G x y w cg _ cx cy h.
  destruct (fill U u w) as [a t].
  pose proof (VIsDefEqU_instN cl (remove_oldest a (bottom_at u) cg) h t) as low.
  now rewrite (@vclosedN_vinst_eq x _ _ cx), (@vclosedN_vinst_eq y _ _ cy) in low.
Qed.

Theorem omega_weakening E c : VEnvWF E -> venv_constants E c = Some omega ->
  inverse_weakening E.
Proof.
  intros wf k. apply (oldest_sufficient E wf), (filled_oldest (VEnvWF_closed wf)).
  intros U u w. exists (VConst c [u]). exact (omega_at k w).
Qed.

Theorem omega_injectivity E c : VEnvWF E -> venv_constants E c = Some omega ->
  SortedSortInjectivity E -> SortedPiCancellation E -> SortedHeadDisjoint E ->
  DefEqInjectivity E.
Proof.
  intros wf k ss pi apart. apply (proj2 (strat_injectivity_iff wf)).
  split; [exact ss|]. split; [exact pi|]. split; [exact apart|].
  intros U n j G H x y wh lift. exact (proj1 (@omega_weakening E c wf k U n j G H x y wh lift)).
Qed.

Print Assumptions omega_at.
Print Assumptions remove_oldest.
Print Assumptions filled_oldest.
Print Assumptions omega_weakening.
Print Assumptions omega_injectivity.
