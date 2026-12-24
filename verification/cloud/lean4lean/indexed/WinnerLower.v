(** Hide only the input, even giving away the output syntax. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.

Definition active d := filter (fun p : word * nat =>
  if list_eq_dec Bool.bool_dec (fst p) (repeat true d) then false else true) (pool d).

Lemma label d w i : In (w,i) (active d) <->
  length w = d /\ w <> repeat true d /\ In i (positions w).
Proof.
  unfold active,pool. rewrite filter_In,found,lengths. cbn [fst].
  destruct (list_eq_dec Bool.bool_dec w (repeat true d));intuition discriminate.
Qed.

Lemma enough d : d * 2^(d-1) <= d + length (active d).
Proof.
  assert (cover : incl (pool d) (pairs (repeat true d) ++ active d)).
  { intros [w i] m. apply found in m as [mem hit]. apply lengths in mem.
    apply in_app_iff. destruct (list_eq_dec Bool.bool_dec w (repeat true d)).
    - left. subst w. apply member;auto.
    - right. apply label;auto. }
  pose proof (NoDup_incl_length (WinnerCount.distinct d) cover) as le.
  rewrite WinnerCount.count,length_app in le. unfold pairs in le.
  now rewrite length_map,number,SupportLadder.full in le.
Qed.

Lemma unique d i j xs :
  val xs (other d i) < val xs (peak d) ->
  val xs (other d j) < val xs (peak d) -> i = j.
Proof.
  intros hi hj. destruct (bounds d i xs) as [_ [out max]].
  destruct (Nat.eq_dec i j);[auto|].
  pose proof (@included d j i xs ltac:(lia) n). lia.
Qed.

Theorem forced d n (t:machine n) :
  (forall w i, length w = d -> w <> repeat true d -> In i (positions w) ->
    run t (edit d w i) <> run t (reference d)) ->
  d * 2^(d-1) <= n+d.
Proof.
  intro diff. pose proof (enough d) as size. rewrite Nat.add_comm.
  eapply Nat.le_trans;[exact size|]. apply Nat.add_le_mono_l.
  rewrite <-(HiddenCount.size t (reference d)).
  apply (@pack _ _ (fun p xs => val xs (edit d (fst p) (snd p)) <> val xs (reference d))).
  - apply NoDup_filter,WinnerCount.distinct.
  - intros [w i] [r j] xs _ _ a b. apply changed_iff in a as [e x],b as [f y].
    cbn [fst snd] in *. rewrite <-e,<-f. f_equal. exact (@unique d i j xs x y).
  - intros [w i] mem. apply label in mem as [m [ne hit]].
    exact (separate (diff w i m ne hit)).
Qed.

Theorem hidden_input d n (t:machine n) (P:VEnv -> Prop) :
  (P = collapsed \/ P = fun E => at_number E (S (S d))) ->
  (forall u, vlevel_wf (S d) u -> (run t u = true <-> P (stage d u))) ->
  d * 2^(d-1) <= n+d.
Proof.
  intros choice ok. apply (@forced d n t). intros w i len ne hit.
  assert (pos : 0 < d) by (pose proof (WinnerFocus.size hit);lia).
  destruct (valid_pair d w i) as [base alt].
  pose proof (@accepted d w i len ne hit) as good. pose proof (rejected pos) as bad.
  intro eq. specialize (ok (reference d) base) as x. specialize (ok _ alt) as y.
  rewrite eq in y. destruct choice as [-> | ->];cbn beta in x,y;tauto.
Qed.

Print Assumptions label.
Print Assumptions enough.
Print Assumptions unique.
Print Assumptions forced.
Print Assumptions hidden_input.
