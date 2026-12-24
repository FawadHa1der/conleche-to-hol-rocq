(** For any d+1 parameters force 2^d-2 distinct adaptive output
    queries in a single tree, at total collapse or selector rank d+1. *)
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
From Joint Require Import SupportWeight SupportLadder.

Definition world_at d v := world (fun _ => input d) (fun _ => d) [(nameF,v)].

Lemma installation d v : vlevel_wf (S d) v ->
  valid (fun _ => input d) (fun _ => d) [(nameF,v)].
Proof.
  intro wet. split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros n z [eq|[]]. injection eq as <- <-. exact (conj (proj1 (wf d)) wet).
Qed.

Lemma unbounded d t : exists xs, val xs (input d) <= S d /\ t <= val xs (base d).
Proof.
  set (xs := slots (repeat true d) 1 ++ [t]). exists xs.
  destruct (assignment (repeat true d) (le_n 1) [t]) as [code' [le _]].
  rewrite repeat_length in code',le. fold xs in code',le.
  pose proof (proj1 (proj1 (signal d xs (VLParam d)) code')) as grows.
  assert (signal_at : val xs (VLParam d) = t).
  { unfold xs. cbn [vlevel_eval]. replace d with (length (slots (repeat true d) 1)) at 1
      by now rewrite width_slots,repeat_length. apply nth_middle. }
  unfold base. cbn [vlevel_eval]. rewrite price,code',full. lia.
Qed.

Lemma start d : val [] (input d) = 0.
Proof.
  rewrite price. induction d as [|d ih];[reflexivity|].
  cbn [peak code vlevel_eval]. rewrite nth_overflow by (cbn;lia). cbn [Nat.ltb Nat.leb weight]. lia.
Qed.

Theorem except d b : b <> d -> exists xs, leap (input d) (base d) b xs.
Proof.
  intro ne. destruct (lt_dec b d).
  - exists []. split;[rewrite start;lia|].
    unfold base. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
  - destruct (unbounded d (S b)) as [xs [le hit]]. exists xs. split;lia.
Qed.

Theorem failure d : 0 < d ->
  ~at_number (world_at d (base d)) (S d) /\ ~collapsed (world_at d (base d)).
Proof.
  intro pos. pose proof (installation (proj2 (wf d))) as ok.
  assert (no : ~crosses (fun _ => input d) [(nameF,base d)] d).
  { intros (n & y & xs & [eq|[]] & hi). injection eq as <- <-. exact (misses pos hi). }
  unfold world_at. rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok). split;[intro all;apply no,all;lia|intros [all _];apply no,all].
Qed.

Theorem success w : interior w ->
  at_number (world_at (length w) (change w)) (S (length w)) /\
  collapsed (world_at (length w) (change w)).
Proof.
  intro yes. pose proof (installation (wf_change w)) as ok.
  assert (all : forall b, crosses (fun _ => input (length w)) [(nameF,change w)] b).
  { intro b. destruct (Nat.eq_dec b (length w)) as [->|ne].
    - destruct (repairs yes) as [xs hi]. exists nameF,(change w),xs. now split;[left|].
    - destruct (except ne) as [xs [lo hi]]. exists nameF,(change w),xs.
      split;[now left|]. split;[exact lo|]. unfold change. cbn [vlevel_eval]. lia. }
  unfold world_at. rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok). repeat split;auto.
  destruct (unbounded (length w) (S (S (length w) + depth (change w)))) as [xs [lo hi]].
  exists nameF,(change w),xs. split;[now left|]. unfold gap,change in *. cbn [vlevel_eval]. lia.
Qed.

Theorem distinct_words d n (t:machine n) :
  (forall w, length w = d -> interior w -> run t (change w) <> run t (base d)) ->
  2^d <= n + 2.
Proof.
  intro different.
  assert (cover : incl (words d)
    (repeat false d :: repeat true d :: map (code d) (transcript t (base d)))).
  { intros w m. apply lengths in m. subst d.
    destruct (list_eq_dec Bool.bool_dec w (repeat false (length w))) as [e|f];[now left|].
    right. destruct (list_eq_dec Bool.bool_dec w (repeat true (length w))) as [e|g];[now left|].
    right. destruct (HiddenCount.separate (different w eq_refl (conj f g))) as [xs [hit diff]].
    apply in_map_iff. exists xs. split;[now apply decode|assumption]. }
  pose proof (NoDup_incl_length (distinct d) cover) as le.
  rewrite SparseQueries.count in le. cbn [length] in le. rewrite length_map,HiddenCount.size in le. lia.
Qed.

Theorem lower_total d n (t:machine n) :
  (forall v, vlevel_wf (S d) v -> (run t v = true <-> collapsed (world_at d v))) ->
  2^d <= n + 2.
Proof.
  intro ok. destruct d as [|d];[cbn;lia|]. apply (@distinct_words (S d) n t).
  intros w len inside. destruct (success inside) as [_ yes]. pose proof (wf_change w) as wet.
  rewrite len in wet,yes. intro eq. apply (proj2 (failure (Nat.lt_0_succ d))).
  apply (ok _ (proj2 (wf _))). rewrite <-eq. apply (ok _ wet). exact yes.
Qed.

Theorem lower_rank d n (t:machine n) :
  (forall v, vlevel_wf (S d) v -> (run t v = true <-> at_number (world_at d v) (S d))) ->
  2^d <= n + 2.
Proof.
  intro ok. destruct d as [|d];[cbn;lia|]. apply (@distinct_words (S d) n t).
  intros w len inside. destruct (success inside) as [yes _]. pose proof (wf_change w) as wet.
  rewrite len in wet,yes. intro eq. apply (proj1 (failure (Nat.lt_0_succ d))).
  apply (ok _ (proj2 (wf _))). rewrite <-eq. apply (ok _ wet). exact yes.
Qed.

Print Assumptions installation.
Print Assumptions unbounded.
Print Assumptions start.
Print Assumptions except.
Print Assumptions failure.
Print Assumptions success.
Print Assumptions distinct_words.
Print Assumptions lower_total.
Print Assumptions lower_rank.
