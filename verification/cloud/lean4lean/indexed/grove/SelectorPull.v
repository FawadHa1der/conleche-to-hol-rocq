(** Fresh definitions need not satisfy the sparse interpretation that
    maps all constants to the empty graph. Pull the open generic test
    into the old theory first. The extra context is arbitrary. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratClosed Elimination ErasedRank GenericRank Spectrum
  Unbounded CollapseTest Pullback PullTrace TwoBound SparseGraph SparseUniverse
  SparseEval SparseSound SparseCast SparseHistory SparseSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Theorem pull_upper E F n k :
  interpreted n E -> Pull F E -> VEnvWF F -> at_number F k -> k<=n.
Proof.
  intros model pull wf sel. destruct (le_dec k n);[assumption|].
  pose proof (@downward F k (S n) wf ltac:(lia) sel) as next.
  set (v:=strat_numeral (S n)).
  pose proof (@erased_generic F 0 v (strat_numeral_wf (S n))
    (@numeric_erasure F (S n) 0 wf next)) as test.
  destruct (pull 0 _ _ _ _ (@generic_wf F 0 v (strat_numeral_wf (S n))) test)
    as (f&K&cm&wk&mapped).
  cbn [cm_ctx generic_context] in mapped.
  rewrite !(cm_bvar cm),(cm_sort cm) in mapped.
  destruct (u_split n) as (x&y&a&b&apart).
  set (s:=fun _ : nat => fun _ : token => False).
  assert (base:El (eval n [] s (VSort v)) (U n n)).
  { cbn [eval]. unfold v. rewrite strat_numeral_eval. apply u_sort. }
  pose proof (@env_cons n [] K s (VSort v) _ (env_empty n [] K) base) as g.
  pose proof (@env_cons n [] _ _ (VBVar 0) x g a) as h.
  pose proof (@env_cons n [] _ _ (VBVar 1) y h b) as j.
  exfalso. exact (apart (proj1 (model _ _ _ _ _ mapped [] _ j))).
Qed.

Theorem interval E F n : VEnvWF F -> venv_ordered E F -> Pull F E ->
  interpreted n E -> at_number E n ->
  ~collapsed F /\ (forall k,at_number F k <-> k<=n) /\
    (forall W u,vlevel_wf W u -> (equal_selectors F W u <-> bounded_by u n)).
Proof.
  intros wf ext pull model [T low].
  assert (keep:at_number F n) by (exists T;exact (VEnvOrdered_preserve_VIsDefEq ext low)).
  assert (numeric:forall k,at_number F k <-> k<=n).
  { intro k. split;[apply (pull_upper model pull wf)|intro le;exact (@downward F n k wf le keep)]. }
  assert (noc:~collapsed F).
  { intro bad. pose proof (proj1 (numeric (S n)) (two_high wf bad (S n))). lia. }
  split;[assumption|]. split;[assumption|]. intros W u wu.
  rewrite (selector_spectrum wf wu),bound_iff. destruct (ceiling u) as [m|];[apply numeric|tauto].
Qed.

Definition stable E F v :=
  venv_ordered E F /\ Pull F E /\ VEnvWF F /\
  (collapsed F <-> ceiling v=None) /\
  (forall W u, vlevel_wf W u -> (equal_selectors F W u <-> covers v u=true)).

Theorem transport E F W v :
  vlevel_wf W v -> venv_add_induct venv_empty (Elim.decl W v)=Some E ->
  VEnvWF F -> venv_ordered E F -> Pull F E -> stable E F v.
Proof.
  intros w add wf ext pull. split;[assumption|]. split;[assumption|]. split;[assumption|].
  destruct (ceiling v) as [n|] eqn:cut.
  - destruct (@finite_semantics E W v w add n cut) as [model sel].
    destruct (interval wf ext pull model sel) as [noc [_ spec]].
    split;[intuition discriminate|]. intros U u wu. rewrite (spec U u wu),bound_iff.
    unfold covers. rewrite cut. destruct (ceiling u);[symmetry;apply Nat.leb_le|split;[contradiction|discriminate]].
  - pose proof (collapse_monotone (VEnvDeclsWF_to_VEnvWF (Elim.step w add)) wf ext
        (proj2 (collapse_ceiling w add) cut)) as all.
    split;[tauto|]. intros U u wu. unfold covers. rewrite cut.
    rewrite (selector_spectrum wf wu). destruct (ceiling u) as [m|];split;intro;try reflexivity;
      [exact (two_high wf all m)|exact all].
Qed.

Print Assumptions pull_upper.
Print Assumptions interval.
Print Assumptions transport.
