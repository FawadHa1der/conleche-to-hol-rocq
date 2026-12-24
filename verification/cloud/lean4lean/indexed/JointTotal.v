(** Decide both output regularity and total collapse, with no
    promise on the syntax or depth of either hidden level. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.
From Joint Require Import BothTotal BothTotalLower BothTotalExact.

Definition solves k n (t:strategy n) :=
  forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v ->
    (result t u v = true <-> peaks (S k) v /\ collapsed (env k u v)).
Definition safe k n (t:strategy n) (H:nat -> nat) :=
  forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v -> within t u v (H (val [] v)).

Fixpoint output_trace n (t:strategy n) u v :=
  match t with
  | return_bool _ => []
  | ask_input xs f => output_trace (f (val xs u)) u v
  | ask_output xs f => xs :: output_trace (f (val xs v)) u v
  end.

Lemma total n (t:strategy n) u v : spent t u v + length (output_trace t u v) = n.
Proof.
  induction t as [b|n xs f ih|n xs f ih];cbn [spent length output_trace];[reflexivity| |].
  - specialize (ih (val xs u)). lia.
  - specialize (ih (val xs v)). lia.
Qed.

Lemma separate n (t:strategy n) u v w :
  result t u w <> result t u v ->
  exists xs, In xs (output_trace t u v) /\ val xs w <> val xs v.
Proof.
  induction t as [b|n xs f ih|n xs f ih];cbn [result output_trace];intro diff.
  - contradiction.
  - exact (ih _ diff).
  - destruct (Nat.eq_dec (val xs w) (val xs v)) as [eq|ne].
    + rewrite eq in diff. destruct (ih _ diff) as [ys [m hit]]. exists ys. now split;[right|].
    + exists xs. split;[now left|assumption].
Qed.

Lemma output_bound n (t:strategy n) u v h :
  within t u v h -> forall xs, In xs (output_trace t u v) -> forall i, nth i xs 0 <= h.
Proof.
  induction t as [b|n ys f ih|n ys f ih];intros cap xs m i;[inversion m| |].
  - exact (ih _ (proj2 cap) xs m i).
  - destruct m as [<-|m]. exact (proj1 cap i). exact (ih _ (proj2 cap) xs m i).
Qed.

Theorem count n (t:strategy n) u v (g:nat -> VLevel) k :
  (forall i j xs, i < k -> j < k ->
    val xs (g i) <> val xs v -> val xs (g j) <> val xs v -> i = j) ->
  (forall i, i < k -> result t u (g i) <> result t u v) ->
  spent t u v + k <= n.
Proof.
  intros disjoint differ.
  assert (cover : incl (seq 0 k) (map (label v g k) (output_trace t u v))).
  { intros i m. apply in_seq in m. assert (lt : i < k) by lia.
    destruct (separate (differ i lt)) as [xs [mem ne]].
    apply in_map_iff. exists xs. split;[|assumption].
    exact (@hit v g k disjoint i xs lt ne). }
  pose proof (NoDup_incl_length (seq_NoDup k 0) cover) as le.
  rewrite length_seq,length_map in le. pose proof (total t u v). lia.
Qed.

Section Last.
Context {k n:nat} {t:strategy n} (ok:solves k t).
Variable v:VLevel.
Hypothesis wf:vlevel_wf (S k) v.
Hypothesis good:peaks (S k) v.
Hypothesis all:forall i, i < S k -> live v i = true.

Theorem last : exists u, vlevel_wf (S k) u /\ result t u v = true /\ S k <= spent t u v.
Proof.
  destruct (formed (S k)) as [full_w _].
  assert (base : result t (full (S k)) v = false).
  { apply not_true_is_false. rewrite (@ok _ _ full_w wf),(@witness k _ _ full_w wf good).
    intros [_ (i & m & z & _)]. unfold unit,full in z.
    pose proof (@collect_lower (seq 0 (S k)) (ray i 1) i ltac:(apply in_seq;lia)) as ge.
    rewrite ray_at,Nat.eqb_refl in ge. lia. }
  assert (scope : forall i, In i (seq 0 (S k)) -> i < S k) by (intros i m;apply in_seq in m;lia).
  assert (alt : forall i, In i (seq 0 (S k)) -> result t (mask (S k) i) v = true).
  { intros i m. destruct (controlled (scope i m)) as [wi _].
    rewrite (@ok _ _ wi wf),(@witness k _ _ wi wf good). split;[assumption|].
    exists i. split;[apply scope,m|]. split;[|apply all,scope,m].
    assert (z : val (ray i 1) (omit (S k) i) = 0).
    { apply omit_zero. intros j _ ne. rewrite ray_at. destruct (Nat.eqb_spec j i);congruence. }
    unfold unit,mask. cbn [vlevel_eval]. now rewrite z. }
  destruct (@late (S k) n t v _ (seq_NoDup (S k) 0) ltac:(discriminate) scope base alt)
    as (i & m & le).
  rewrite length_seq in le. exists (mask (S k) i). exact (conj (proj1 (controlled (scope i m))) (conj (alt i m) le)).
Qed.
End Last.

Print Assumptions total.
Print Assumptions separate.
Print Assumptions output_bound.
Print Assumptions count.
Print Assumptions last.
