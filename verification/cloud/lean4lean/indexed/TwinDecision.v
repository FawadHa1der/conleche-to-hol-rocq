(** Decide the part of dual typing that compares selectors, levels
    and constructors. The worst-case uniform grid bound is sharp. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import SharedLevel PrefixMatchBridge PrefixMatchStream
  LimitDecl LimitGate TwinTyped TwinSpectrumGrid TwinSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition accepts U v i j b w :=
  scoped U v && scoped U j && scoped U w && same U v j && same U v w &&
  (Bool.eqb i b || same U v VLZero).

Theorem exact ds tr E U G v M l r i j b w :
  chunks ds -> certified ds tr E -> find_decl nameF ds = Some small -> VCtxWF E U G ->
  (VExprWF E U G (spine v M l r (tag i j) (leaf b w)) <->
   inputs E U G v M l r /\ accepts U v i j b w = true).
Proof.
  intros formed state hit ctx. rewrite (exact_call formed state hit ctx).
  unfold accepts. rewrite !andb_true_iff,orb_true_iff,Bool.eqb_true_iff,!scoped_exact.
  split.
  - intros (arg & hv & hj & hw & vj & vw & test).
    rewrite (same_exact hv hj),(same_exact hv hw),(@same_exact U v VLZero hv I).
    tauto.
  - intros [arg [[[[[hv hj] hw] vj] vw] test]].
    apply (same_exact hv hj) in vj. apply (same_exact hv hw) in vw.
    rewrite (@same_exact U v VLZero hv I) in test. tauto.
Qed.

Fixpoint base d := match d with
  | 0 => VLParam 1
  | S k => VLSucc (base k)
  end.
Definition rival d := VLMax (VLIMax (VLParam 0) (VLParam 1)) (base d).

Lemma height d :
  vlevel_wf 2 (base d) /\ depth (base d) = d /\
  forall xs, vlevel_eval xs (base d) = d + nth 1 xs 0.
Proof.
  induction d as [|d [wf [dep val]]];cbn [base depth vlevel_eval vlevel_wf].
  - repeat split;try lia.
  - rewrite dep. split;[exact wf|]. split;[reflexivity|]. intro xs. now rewrite val.
Qed.

Theorem sharp d :
  vlevel_wf 2 (base d) /\ vlevel_wf 2 (rival d) /\
  depth (base d) = d /\ depth (rival d) = d /\
  (forall xs, nth 0 xs 0 <= S d ->
    vlevel_eval xs (base d) = vlevel_eval xs (rival d)) /\
  vlevel_eval [S (S d);1] (base d) <> vlevel_eval [S (S d);1] (rival d) /\
  same 2 (base d) (rival d) = false.
Proof.
  destruct (height d) as [wf [dep val]].
  assert (other : vlevel_wf 2 (rival d)) by (unfold rival;cbn [vlevel_wf];repeat split;auto;lia).
  assert (diff : vlevel_eval [S (S d);1] (base d) <> vlevel_eval [S (S d);1] (rival d)).
  { unfold rival. cbn [vlevel_eval]. rewrite val. cbn [nth]. unfold vlevel_imax_nat. lia. }
  split;[exact wf|]. split;[exact other|]. split;[exact dep|]. split.
  - unfold rival. cbn [depth]. now rewrite dep.
  - split.
    + intros xs h. unfold rival. cbn [vlevel_eval]. rewrite val.
      unfold vlevel_imax_nat. destruct (nth 1 xs 0);lia.
    + split;[exact diff|]. apply Bool.not_true_is_false. intro yes.
      exact (diff (proj1 (same_exact wf other) yes _)).
Qed.

Print Assumptions exact.
Print Assumptions height.
Print Assumptions sharp.
