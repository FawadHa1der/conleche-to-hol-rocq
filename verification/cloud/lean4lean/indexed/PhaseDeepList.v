(** Each continuation of the deep strategy after the delayed lines
    and one marker reading can be implemented as a single list.
    These bounds hold even for arbitrary first-round replies. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SparseGate HiddenModel HiddenCount WindowCount SignalRoute
  TriplePack TripleFill JointDeepBounds.
From Joint Require MarkerCount MarkerSplit PeakMachine PeakStatic DepthRows
  DepthTotal DepthTest JointDeepRows WinnerHeight DeepRoster.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation spare := DepthTest.spare.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation bounded := WinnerHeight.bounded.

Definition batch := (list (list nat) * (list nat->bool))%type.
Definition ready q n (B:batch) := length (fst B)<=n /\ bounded q (fst B).
Definition ask (B:batch) u := snd B (answer (fst B) u)=true.
Definition check d (qs:list (list nat)) : batch :=
  (qs,fun rs=>hitb d qs (DeepRoster.lookup qs rs)).

Lemma check_ok n d qs u : length qs<=n ->
  (ask (check d qs) u <-> run (DepthTest.check n d qs) u=true).
Proof.
  intro fit. rewrite (@DepthTest.exact n d qs u fit).
  exact (@hit_ok d qs u _ (@DeepRoster.replay qs u)).
Qed.

Definition low h k q f := check (h+k)
  (DepthRows.rows h k (h+k) q f (indices k) (MarkerCount.tickets h k)).

Lemma low_size h k q f : 0<h -> length (fst (low h k q f))<=spare h k.
Proof.
  intro pos. pose proof (@DepthRows.price h k (h+k) q f _ _ (@all_fit h k pos)) as le.
  unfold indices in le. rewrite length_seq,MarkerCount.count in le.
  cbn [low check fst]. unfold indices,spare,MarkerSplit.charge. lia.
Qed.

Lemma low_fit h k q f : 0<h -> S (width h k)<=q ->
  length (fst (low h k q f))<=spare h k /\ bounded q (fst (low h k q f)).
Proof.
  intros pos bound. split;[now apply low_size|].
  cbn [low check fst]. apply JointDeepRows.rows_ok. exact bound.
Qed.

Lemma low_read h k q f u : 0<h ->
  (snd (low h k q f) (answer (fst (low h k q f)) u)=true <-> run (DepthTest.low h k q f) u=true).
Proof.
  intro pos. exact (@check_ok (spare h k) (h+k) _ u (@low_size h k q f pos)).
Qed.

Definition axes_list h k : batch :=
  (map axis (seq 0 (h+k)),existsb (Nat.eqb 0)).

Lemma axes_fit h k q : 0<h -> 1<=q ->
  length (fst (axes_list h k))<=S (spare h k) /\ bounded q (fst (axes_list h k)).
Proof.
  intros pos bound. cbn [axes_list fst]. split.
  - rewrite length_map,length_seq. exact (proj2 (@DepthTotal.room h k pos)).
  - apply Forall_forall. intros x mem. apply in_map_iff in mem as [i [<- _]]. now apply axis_ok.
Qed.

Lemma axes_read h k u :
  (snd (axes_list h k) (answer (fst (axes_list h k)) u)=true <-> axes h k u).
Proof.
  cbn [axes_list fst snd]. unfold answer,axes. rewrite existsb_exists,map_map.
  split.
  - intros [x [mem off]]. apply in_map_iff in mem as [i [<- idx]].
    apply in_seq in idx. exists i. split;[lia|apply Nat.eqb_eq in off;auto].
  - intros [i [lt zero]]. exists (vlevel_eval (axis i) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now rewrite zero.
Qed.

Print Assumptions check_ok.
Print Assumptions low_size.
Print Assumptions low_fit.
Print Assumptions low_read.
Print Assumptions axes_fit.
Print Assumptions axes_read.
