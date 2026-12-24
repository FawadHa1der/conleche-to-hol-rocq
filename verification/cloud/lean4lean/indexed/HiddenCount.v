(** Disjoint witnesses give a lower bound even when each query
    depends on the complete sequence of earlier numerical answers. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel AxisPrefixDetect HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition solves_at U d n (t:machine n) :=
  forall v, vlevel_wf U v -> depth v <= d -> run t v = recognize U v.

(** Follow only the reference input. Every input with a different
    decision must first disagree somewhere on this same path. *)
Fixpoint transcript n (t:machine n) f :=
  match t with
  | stop _ => []
  | query xs next => xs :: transcript (next (val xs f)) f
  end.

Lemma size n (t:machine n) f : length (transcript t f) = n.
Proof. induction t;[reflexivity|cbn;f_equal;auto]. Qed.

Lemma separate n (t:machine n) f h :
  run t h <> run t f ->
  exists xs, In xs (transcript t f) /\ val xs h <> val xs f.
Proof.
  induction t as [b|n xs next ih];[cbn;tauto|].
  cbn [run transcript]. destruct (Nat.eq_dec (val xs h) (val xs f)) as [eq|ne].
  - rewrite eq. intro diff. destruct (ih _ diff) as [ys [m hit]].
    exists ys. split;[now right|assumption].
  - intro. exists xs. split;[now left|assumption].
Qed.

Section Witnesses.
Variables (f:VLevel) (g:nat -> VLevel) (k:nat).
Hypothesis disjoint : forall i j xs, i < k -> j < k ->
  val xs (g i) <> val xs f -> val xs (g j) <> val xs f -> i = j.

(** Label each query by the unique witness it separates, using k
    as a sentinel when there is none. *)
Definition label xs :=
  match find (fun i => negb (val xs (g i) =? val xs f)) (seq 0 k) with
  | Some i => i
  | None => k
  end.

Lemma hit i xs : i < k -> val xs (g i) <> val xs f -> label xs = i.
Proof.
  intros bound diff. unfold label. destruct (find _ _) as [j|] eqn:found.
  - apply find_some in found as [m ok]. apply in_seq in m.
    apply negb_true_iff,Nat.eqb_neq in ok.
    exact (@disjoint j i xs ltac:(lia) bound ok diff).
  - pose proof (@find_none _ _ _ found i ltac:(apply in_seq;lia)) as miss.
    apply negb_false_iff,Nat.eqb_eq in miss. contradiction.
Qed.

Theorem count n (t:machine n) :
  (forall i, i < k -> run t (g i) <> run t f) -> k <= n.
Proof.
  intro differ.
  assert (cover : incl (seq 0 k) (map label (transcript t f))).
  { intros i m. apply in_seq in m. assert (bound : i < k) by lia.
    destruct (separate (differ i bound)) as [xs [mem ne]].
    apply in_map_iff. exists xs. split;[apply hit|];assumption. }
  pose proof (NoDup_incl_length (seq_NoDup k 0) cover) as le.
  now rewrite length_seq,length_map,size in le.
Qed.
End Witnesses.

Theorem lower U d n (t:machine n) f (g:nat -> VLevel) k :
  solves_at U d t ->
  (vlevel_wf U f /\ depth f <= d /\ recognize U f = true) ->
  (forall i, i < k -> vlevel_wf U (g i) /\ depth (g i) <= d /\ recognize U (g i) = false) ->
  (forall i j xs, i < k -> j < k ->
    val xs (g i) <> val xs f -> val xs (g j) <> val xs f -> i = j) ->
  k <= n.
Proof.
  intros solve (wf & df & yes) families disjoint.
  apply (@count f g k disjoint n t). intros i lt.
  destruct (families i lt) as (wi & di & no).
  rewrite (solve _ wi di),(solve _ wf df),yes,no. discriminate.
Qed.

Print Assumptions size.
Print Assumptions separate.
Print Assumptions hit.
Print Assumptions count.
Print Assumptions lower.
