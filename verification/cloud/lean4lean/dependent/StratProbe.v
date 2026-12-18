(** Separation by all predicates invariant under component congruence.
    Fixing the target component pair does not require a quotient or a
    choice of representatives. The second component is transported to
    the fixed domain before composing, using the first component. *)
From Stdlib Require Import List Relations.Relation_Operators.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import StratChain StratPath StratUnique.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record PiProbe (U : nat) (D : list VExpr) := {
  probe : VExpr -> VExpr -> Prop;
  probe_congr : forall A B A' B', VCtxWF venv_empty U D ->
    SortedEq venv_empty U D A A' ->
    SortedEq venv_empty U (A :: D) B B' ->
    (probe A B <-> probe A' B')
}.
Arguments probe {U D} _ _ _.

Definition PiProbeInvariant :=
  forall U D A B A' B', VCtxWF venv_empty U D ->
    SortPath venv_empty U D (VForallE A B) (VForallE A' B') ->
    forall test : PiProbe U D, probe test A B <-> probe test A' B'.

Definition ProbeClass U D A B A' B' :=
  SortedEq venv_empty U D A A' /\ SortedEq venv_empty U (A :: D) B B'.

Lemma strat_probe_class_step U D A B C F C' F' :
  VCtxWF venv_empty U D ->
  SortedEq venv_empty U D C C' -> SortedEq venv_empty U (C :: D) F F' ->
  ProbeClass U D A B C F -> ProbeClass U D A B C' F'.
Proof.
  intros wg dom [v body] [[u ac] bf]. split.
  - exact (strat_empty_sorted_trans wg (ex_intro _ u ac) dom).
  - pose proof (VIsDefEq_defeqDF_l (VEnvWF_closed VEnvWF_empty) (VDF_symm ac) body)
      as lifted.
    exact (strat_empty_sorted_trans (strat_cons wg (VIsDefEq_refl_l ac))
      bf (ex_intro _ v lifted)).
Qed.

Definition strat_class_probe U D (A B : VExpr) : PiProbe U D.
Proof.
  refine {| probe := ProbeClass U D A B |}.
  intros C F C' F' wg dom body. split.
  - exact (strat_probe_class_step wg dom body).
  - destruct dom as [u eq]. destruct body as [v h].
    pose proof (VIsDefEq_defeqDF_l (VEnvWF_closed VEnvWF_empty) eq (VDF_symm h)) as moved.
    exact (strat_probe_class_step wg (ex_intro _ u (VDF_symm eq)) (ex_intro _ v moved)).
Defined.

Lemma strat_path_type_left E U G A B :
  SortPath E U G A B -> VIsType E U G A.
Proof.
  intros h. induction h; [|exact IHh1].
  destruct H as [u eq]. exists u; exact (VIsDefEq_refl_l eq).
Qed.

Theorem strat_probe_direct :
  PiProbeInvariant -> SortedPiCancellation venv_empty.
Proof.
  intros inv U D A B A' B' wg h.
  assert (path : SortPath venv_empty U D (VForallE A B) (VForallE A' B')).
  { apply t_step. exact h. }
  destruct (strat_path_type_left path) as [u ty].
  destruct (VHasType_forallE_inv VEnvWF_empty ty) as [ha hb].
  exact (proj1 (inv _ _ _ _ _ _ wg path (@strat_class_probe U D A B)) (conj ha hb)).
Qed.

Theorem strat_probe_cancel :
  PiProbeInvariant -> PathPiCancellation venv_empty.
Proof.
  intros inv U D A B A' B' wg path.
  destruct (@strat_probe_direct inv _ _ _ _ _ _ wg (strat_empty_contract wg path))
    as [dom body]. split; apply t_step; assumption.
Qed.

Theorem strat_probe_exact :
  PiProbeInvariant <-> SortedPiCancellation venv_empty.
Proof.
  split; [exact strat_probe_direct |].
  intros pi U D A B A' B' wg path test.
  destruct (pi _ _ _ _ _ _ wg (strat_empty_contract wg path)) as [dom body].
  exact (@probe_congr _ _ test _ _ _ _ wg dom body).
Qed.

Print Assumptions strat_probe_direct.
Print Assumptions strat_probe_cancel.
Print Assumptions strat_probe_exact.
