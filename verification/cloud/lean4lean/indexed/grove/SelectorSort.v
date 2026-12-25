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
From Joint Require Import PrefixMatchReplay HighObserver.
From Grove Require Import SelectorPull.
From LeanPort Require Import StrongTyping.
From Joint Require Import StratChain StratGeneric StrengthClosed Overlap Universal Fragment.

Lemma three F U u : VEnvWF F -> vlevel_wf U u ->
  equal_selectors F U (above u) -> at_number F 3.
Proof.
  intros wf wu sel. apply (selector_spectrum wf (v:=above u) wu) in sel.
  destruct (ceiling (above u)) as [n|] eqn:cut;[|exact (two_high wf sel 3)].
  apply ceiling_some in cut. specialize (cut []). rewrite strat_numeral_eval in cut.
  cbn [above vlevel_eval] in cut. exact (@downward F n 3 wf ltac:(lia) sel).
Qed.

(** A converse, independent of any sparse model or particular history. *)
Lemma convertible F U G u x P : VEnvWF F -> VCtxWF F U G -> at_number F 3 ->
  VHasType F U G (VSort u) (VSort VLZero) -> VExprWF F U G x ->
  VHasType F U G P (VSort VLZero) -> VHasType F U G (VApp (VSort u) x) P.
Proof.
  intros wf wg high h [T tx] p.
  pose proof (@downward F 3 1 wf ltac:(lia) high) as one.
  pose proof (prop_self wf high wg) as form.
  destruct (VIsDefEq_isType wf wg tx) as [v a].
  pose proof (strat_prop_product (VIsDefEq_sort_r wf wg a) a
    (VIsDefEq_weak T (VEnvWF_closed wf) p)) as prod.
  pose proof (VHasType_app (prop_cast wf one wg form prod h) tx) as out.
  now rewrite vinst0_vlift in out.
Qed.

Section Test.
Context {E F:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v)=Some E)
  (base:stable E F v).
Context {U:nat} {G:list VExpr} {u:VLevel} (wg:VCtxWF F U G) (wu:vlevel_wf U u).

Theorem test :
  VHasType F U G (VSort u) (VSort VLZero) <-> equal_selectors F U (above u).
Proof.
  destruct base as [ext [pull [wf [_ spec]]]]. split.
  - intro h. destruct (pull _ _ _ _ _ wg h) as (f&K&cm&wk&mapped).
    rewrite !(cm_sort cm) in mapped.
    destruct (proj1 (@SparseHistory.sort_test_at E W v w add U _ u wk wu) mapped) as [T q].
    exists T. exact (VEnvOrdered_preserve_VIsDefEq ext q).
  - intro sel. apply (spec U (above u) wu) in sel.
    apply (@spectrum_exact E W v w add U (above u) wu) in sel.
    pose proof (proj2 (@SparseHistory.sort_test_at E W v w add U [] u I wu) sel) as old.
    exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VEnvOrdered_preserve_VIsDefEq ext old)).
Qed.

Theorem operator x :
  VExprWF F U G (VApp (VSort u) x) <-> equal_selectors F U (above u) /\ VExprWF F U G x.
Proof.
  pose proof base as [ext [pull [wf _]]]. split.
  - intros [T typed]. destruct (pull _ _ _ _ _ wg typed) as (f&K&cm&wk&mapped).
    rewrite !(cm_app cm),!(cm_sort cm) in mapped.
    destruct (proj1 (@SparseHistory.sort_operator E W v w add U _ u _ wk wu)
      (ex_intro _ _ mapped)) as [[A q] _].
    split;[exists A;exact (VEnvOrdered_preserve_VIsDefEq ext q)|].
    destruct (VExprWF_app_inv wf wg (ex_intro _ _ typed)) as [B [C [_ arg]]]. now exists B.
  - intros [sel arg]. exists strat_bottom. exact (convertible wf wg (three wf wu sel)
      (proj2 test sel) arg (strat_bottom_typed F U G)).
Qed.
End Test.

Print Assumptions three.
Print Assumptions convertible.
Print Assumptions test.
Print Assumptions operator.
