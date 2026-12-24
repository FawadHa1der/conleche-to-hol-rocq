(** Every positive cut has two possible witnesses. A diagonal
    crossing is visible with all coordinates equal to the cut.
    Otherwise the row carries the signal on a fixed assignment. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF ZeroFace SparseGate
  SparseQueries SparseLast SparseLastCost SparseCap SparseUpper SparseRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import PenaltyRay PenaltyUpper.

Definition line d (b:nat) := repeat b (arity d).

Lemma line_at d b i : i < arity d -> nth i (line d b) 0 = b.
Proof. intro h. unfold line. assert (m : i < length (repeat b (arity d))) by now rewrite repeat_length. rewrite (nth_indep _ _ b m). apply nth_repeat. Qed.

Lemma line_small d b : val (line d b) (input d) <= b.
Proof.
  pose proof (@small _ (line d b) _ b (input_wf d)
    ltac:(intros i m;now rewrite line_at by assumption)).
  rewrite (proj2 (proj2 (proj2 (base d)))) in H. lia.
Qed.

(** Move away from the diagonal, allowing the set of active slots
    to grow. Only coordinates above the diagonal can give an increase. *)
Lemma propagate U xs ys zs v t : vlevel_wf U v ->
  (forall i, i < U -> 0 < nth i xs 0 -> 0 < nth i ys 0 /\ 0 < nth i zs 0) ->
  (forall i, i < U -> nth i ys 0 < nth i xs 0 -> t <= nth i zs 0) ->
  (0 < val xs v -> 0 < val ys v /\ 0 < val zs v) /\
  (val ys v < val xs v -> t <= val zs v).
Proof.
  intros wf live hi. induction v as [|v ih|a ih b jh|a ih b jh|i];
    cbn [vlevel_eval vlevel_wf] in *.
  - lia.
  - specialize (ih wf);lia.
  - specialize (ih (proj1 wf));specialize (jh (proj2 wf));lia.
  - specialize (ih (proj1 wf));specialize (jh (proj2 wf)).
    unfold vlevel_imax_nat. destruct (val xs b),(val ys b),(val zs b);lia.
  - exact (conj (live _ wf) (hi _ wf)).
Qed.

Lemma lift_cut d v xs b : vlevel_wf (arity d) v -> 0 < b ->
  val xs (input d) <= b -> val (line d b) v <= b -> b < val xs v ->
  carries d (read_word d xs) v.
Proof.
  intros wf pos lo down up.
  assert (signal : val xs (input d) < nth 0 xs 0).
  { destruct (le_lt_dec (nth 0 xs 0) b) as [small|high];[|lia].
    assert (bad : val xs v <= val (line d b) v).
    { apply (@ZeroFace.mono _ _ _ _ wf). intros [|i] m;rewrite line_at by assumption.
      - exact small.
      - pose proof (@only d xs (S i) m ltac:(lia));lia. }
    lia. }
  intros [|t];[lia|]. refine (proj2 (@propagate _ xs (line d b) _ v (S t) wf _ _) ltac:(lia)).
  - intros i m positive. rewrite line_at by assumption. split;[assumption|].
    pose proof (@fill_at d xs t signal i m) as h. rewrite map_zero in h by (unfold pulse;reflexivity).
    unfold pulse in h. destruct (_ <=? _) in h;lia.
  - intros [|i] m high;rewrite line_at in high by assumption;[reflexivity|].
    pose proof (@only d xs (S i) m ltac:(lia));lia.
Qed.

Theorem cut d v b : vlevel_wf (arity d) v -> 0 < b ->
  (crosses (fun _ => input d) [(nameF,v)] b <->
     b < val (line d b) v \/ exists w, In w (words d) /\ carries d w v).
Proof.
  intros wf pos. split.
  - intros (n & y & xs & [eq|[]] & lo & hi). injection eq as <- <-.
    destruct (lt_dec b (val (line d b) v));[now left|].
    right. exists (read_word d xs). split.
    + apply lengths. unfold read_word. now rewrite length_map,length_seq.
    + exact (@lift_cut d v xs b wf pos lo ltac:(lia) hi).
  - intros [up|[w [m go]]].
    + exists nameF,v,(line d b). split;[now left|exact (conj (line_small d b) up)].
    + exists nameF,v,(encode d (bits w) (S b)). split;[now left|].
      pose proof (@cheap d (bits w) (S b) d (le_n _)). split;[lia|apply go].
Qed.

Lemma project d v b k : vlevel_wf (arity d) v -> 0 < b -> 0 < k ->
  let x := val (line d b) v in
  let y := val (ones d) v in
  let z := val (line d k) v in
  (0 < x -> 0 < y /\ 0 < z) /\ (x <= y \/ x + k <= z + b).
Proof.
  intros wf hb hk. induction v as [|v ih|a ih b' jh|a ih b' jh|i];
    cbn [vlevel_eval vlevel_wf] in *.
  - lia.
  - specialize (ih wf);lia.
  - specialize (ih (proj1 wf));specialize (jh (proj2 wf));lia.
  - specialize (ih (proj1 wf));specialize (jh (proj2 wf)).
    unfold vlevel_imax_nat.
    destruct (val (line d b) b'),(val (ones d) b'),(val (line d k) b');lia.
  - rewrite !line_at,one_at by assumption. lia.
Qed.

Lemma upward d v b : vlevel_wf (arity d) v -> 0 < b ->
  val (ones d) v <= val (line d b) v.
Proof.
  intros wf pos. apply (@ZeroFace.mono _ _ _ _ wf).
  intros i m. rewrite one_at,line_at by assumption. lia.
Qed.

Lemma start_pos d v : vlevel_wf (arity d) v ->
  0 < val [1] v -> 0 < val (ones d) v.
Proof.
  intros wf start. eapply Nat.lt_le_trans;[exact start|]. apply (@ZeroFace.mono _ _ _ _ wf).
  intros [|i] m;rewrite one_at by assumption;[reflexivity|]. destruct i;cbn;lia.
Qed.

Print Assumptions line_at.
Print Assumptions line_small.
Print Assumptions propagate.
Print Assumptions lift_cut.
Print Assumptions cut.
Print Assumptions project.
Print Assumptions upward.
Print Assumptions start_pos.
