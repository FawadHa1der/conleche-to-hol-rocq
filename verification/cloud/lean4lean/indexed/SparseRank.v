(** An arbitrary hidden output crosses cut one either at all ones
    or on a consistent assignment with signal two. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace SparseGate SparseQueries.
From Joint Require Import SparseCap SparseUpper SparseLastCost.

Definition ones d := repeat 1 (arity d).

Lemma one_at d i : i < arity d -> nth i (ones d) 0 = 1.
Proof.
  unfold ones. generalize (arity d). revert i. induction i;intros [|n] lt;try lia.
  - reflexivity.
  - cbn. apply IHi. lia.
Qed.

Lemma fill_two d xs : val xs (input d) <= 1 -> 1 < nth 0 xs 0 ->
  forall i, i < arity d ->
   nth i (map (clip 1) xs) 0 <= nth i (probe d (read_word d xs)) 0.
Proof.
  intros lo hi [|i] inside;rewrite map_zero by reflexivity.
  - unfold clip,probe,encode. cbn [nth]. lia.
  - pose proof (@fill d xs ltac:(lia) (S i) inside) as p.
    rewrite map_zero in p by (unfold pulse;reflexivity).
    pose proof (@only d xs (S i) inside ltac:(lia)) as le.
    unfold pulse in p. rewrite (proj2 (Nat.leb_le _ _) le) in p.
    change (Nat.min (nth (S i) xs 0) 1 <= nth (S i) (probe d (read_word d xs)) 0) in p.
    unfold clip. lia.
Qed.

Lemma second d v : vlevel_wf (arity d) v ->
  (crosses (fun _ => input d) [(nameF,v)] 1 <->
   1 < val (ones d) v \/ exists w, In w (words d) /\ 1 < val (probe d w) v).
Proof.
  intro wf. split.
  - intros (n & y & xs & [eq|[]] & lo & hi). injection eq as <- <-.
    destruct (le_lt_dec (nth 0 xs 0) 1) as [cap|big].
    + left. eapply Nat.lt_le_trans;[exact hi|]. apply (@ZeroFace.mono _ v _ _ wf).
      intros i lt. rewrite one_at by assumption. destruct i;[exact cap|].
      exact (Nat.le_trans _ _ _ (@only d xs _ lt ltac:(lia)) lo).
    + right. exists (read_word d xs). split;[apply lengths;unfold read_word;now rewrite length_map,length_seq|].
      pose proof (@leap_clip (input d) v 1 xs (conj lo hi)) as [_ more].
      eapply Nat.lt_le_trans;[exact more|]. apply (@ZeroFace.mono _ v _ _ wf). exact (fill_two lo big).
  - intros [up|[w [mem up]]].
    + exists nameF,v,(ones d). split;[now left|]. split;[|exact up].
      pose proof (@small _ (ones d) (input d) 1 (input_wf d)
        ltac:(intros i ok;now rewrite one_at by assumption)) as hit.
      rewrite (proj2 (proj2 (proj2 (base d)))) in hit. exact hit.
    + exists nameF,v,(probe d w). split;[now left|].
      exact (conj (@cheap d (bits w) 2 d (le_n _)) up).
Qed.

Definition decide_rank d :=
  query [1] (fun x => query (ones d) (fun y =>
    if 0 <? x then scan d (words d) (1 <? y) else padding (length (words d)))).

Theorem upper_rank d v : vlevel_wf (arity d) v ->
  (run (decide_rank d) v = true <-> at_number (world_at d v) 2).
Proof.
  intro wf. unfold world_at. rewrite (rank_exact (installation wf)).
  assert (two : forall P:nat -> Prop, (forall b,b < 2 -> P b) <-> P 0 /\ P 1).
  { intro P. split;[intro h;split;apply h;lia|]. intros [a b] [|[|i]] lt;auto;lia. }
  rewrite two, (first wf), (second wf). cbn [decide_rank run].
  destruct (Nat.ltb_spec 0 (val [1] v));[|rewrite (proj1 (empty _ v));intuition lia].
  rewrite SparseQueries.answers, orb_true_iff, Nat.ltb_lt,existsb_exists.
  setoid_rewrite Nat.ltb_lt. tauto.
Qed.

Lemma rank_safe d : limited 2 (decide_rank d).
Proof.
  split;[constructor;[lia|constructor]|]. intro x. split.
  - unfold ones. apply Forall_forall. intros z hit. apply repeat_spec in hit. lia.
  - intro y. destruct (0 <? x);[apply cap|].
    generalize (length (words d)). intro n. induction n;[exact I|].
    split;[constructor|auto].
Qed.

Lemma weaken n (t:machine n) h b : h <= b -> limited h t -> limited b t.
Proof.
  intro le. induction t as [x|n xs next ih];[exact (fun x => I)|].
  intros [a k]. split;[|intro r;apply ih,k]. eapply Forall_impl;[|exact a]. cbn. intros;lia.
Qed.

Theorem exact_collapse d n h : 0 < d ->
  ((exists t:machine n, limited h t /\ SparseUpper.solves d t) <->
    2^d+1 <= n /\ 3 <= h).
Proof.
  intro pos. split.
  - intros [t [bound ok]]. split.
    + exact (@SparseLastCost.lower d collapsed n t pos (or_intror eq_refl) ok).
    + exact (@required d n h t pos ok bound).
  - intros [le hi]. rewrite <-count,Nat.add_1_r in le.
    induction le as [|n le ih].
    + exists (decide d). split;[exact (weaken hi (safe d))|].
      intros v wf dep. exact (@upper d v wf ltac:(lia)).
    + destruct ih as [t [a b]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact b].
Qed.

Definition computes d n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> depth v = 1 ->
    (run t v = true <-> rank_two (world_at d v)).

Lemma enough d n h : 2^d+2 <= n -> 2 <= h ->
    exists t:machine n, limited h t /\ computes d t.
Proof.
  intros le hi. rewrite <-count in le. replace (length (words d)+2)
    with (S (S (length (words d)))) in le by lia.
  induction le as [|n le ih].
  - exists (decide_rank d). split;[exact (weaken hi (rank_safe d))|].
    intros v wf _. exact (@upper_rank d v wf).
  - destruct ih as [t [a b]]. exists (query [] (fun _ => t)).
    split;[split;[constructor|auto]|exact b].
Qed.

Lemma needed d n h (t:machine n) : computes d t -> limited h t -> 2 <= h.
Proof.
  intros ok cap. apply (@SparseQueries.height d n h t);[|assumption].
  intros w eq. subst d. destruct (base (length w)) as [a [b _]].
  destruct (alternative w) as [c y].
  pose proof (proj2 (ok _ c y) (proj1 (above w))) as hit.
  intro clash. rewrite clash in hit. exact (proj1 (below _) (proj1 (ok _ a b) hit)).
Qed.

Print Assumptions one_at.
Print Assumptions fill_two.
Print Assumptions second.
Print Assumptions upper_rank.
Print Assumptions rank_safe.
Print Assumptions weaken.
Print Assumptions exact_collapse.
Print Assumptions enough.
Print Assumptions needed.
