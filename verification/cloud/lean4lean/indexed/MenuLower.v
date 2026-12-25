From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerPeak
  WinnerFocus WinnerCount WindowCount WindowGuard MarkerCount MarkerWorld MarkerModel FlatList.
From Joint Require WinnerLower DeepLower PeakCount WindowExactCount MenuMasks OutsidePack.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
From Joint Require MenuLive MenuCount FaceMarker.

(** Sum the actual multiplicities. Repetition in the query list is
    allowed. One row pays at most once because masks are distinct. *)
Fixpoint tally h k qs ws :=
  match ws with
  | [] => 0
  | w::tail => length (OutsidePack.rows h k qs w)+tally h k qs tail
  end.

Lemma add_row h k x qs ws : NoDup ws ->
  tally h k (x::qs) ws=tally h k qs ws+
    if in_dec (list_eq_dec Bool.bool_dec) (code (width h k) x) ws then 1 else 0.
Proof.
  intro nd. induction nd as [|w ws fresh nd ih].
  - reflexivity.
  - cbn [tally]. rewrite ih. unfold OutsidePack.rows at 1 2.
    cbn [filter]. unfold OutsidePack.on_mask at 1.
    destruct (list_eq_dec _ _ _) as [eq|ne];
      destruct (in_dec (list_eq_dec Bool.bool_dec) (code (width h k) x) (w::ws)) as [[hd|tl]|miss];
      destruct (in_dec (list_eq_dec Bool.bool_dec) (code (width h k) x) ws) as [yes|no];cbn [length];try lia;
      try (exfalso;apply miss;cbn;auto);try congruence.
  all: exfalso;apply fresh;now rewrite <-eq.
Qed.

Lemma disjoint h k qs :
  tally h k qs (MenuMasks.masks h k)+
    length (filter (fun x=>val x (outside h k)=?0) qs)<=length qs.
Proof.
  induction qs as [|x qs ih].
  - assert (nil:forall ws,tally h k [] ws=0).
    { induction ws;cbn [tally OutsidePack.rows filter length];lia. }
    rewrite nil. reflexivity.
  - rewrite add_row by apply MenuMasks.unique. cbn [filter length].
    destruct (in_dec (list_eq_dec Bool.bool_dec) (code (width h k) x) _) as [live|miss];
      destruct (val x (outside h k)=?0) eqn:test;cbn [length];try lia.
    apply MenuMasks.member in live as [_ [on _]]. exfalso. apply on.
    apply (proj2 (WindowGuard.masks h k x)). now apply Nat.eqb_eq.
Qed.

Lemma charged h k D qs read :
  0<h -> S (S (width h k))<=D -> works h k D qs read ->
  forall ws,incl ws (MenuMasks.masks h k) -> MenuMasks.sum h k ws<=tally h k qs ws.
Proof.
  intros pos deep ok ws. induction ws as [|w ws ih];intro sub;[reflexivity|].
  cbn [tally MenuMasks.sum]. apply Nat.add_le_mono.
  - apply (@MenuLive.per_mask h k D qs read pos deep ok). apply sub. now left.
  - apply ih. intros v m. apply sub. now right.
Qed.

Theorem lower h k D qs read : 0<h -> 0<k -> S (S (width h k))<=D ->
  works h k D qs read -> MenuCount.price h k<=length qs.
Proof.
  intros pos ext deep ok. rewrite <-MenuCount.closed by assumption.
  unfold MenuMasks.total.
  pose proof (@FaceMarker.lower h k D qs read pos ext deep ok).
  pose proof (@charged h k D qs read pos deep ok _ (incl_refl _)).
  pose proof (disjoint h k qs). lia.
Qed.

Print Assumptions add_row.
Print Assumptions disjoint.
Print Assumptions charged.
Print Assumptions lower.
