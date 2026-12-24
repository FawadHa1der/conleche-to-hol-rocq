(** Sharp boundary for static testing of total collapse. With one
    marker and no outside slot, three fixed samples suffice. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch
  SharedBounds SharedSpectrum WindowCount MarkerWorld PeakCuts PeakStatic.
From Joint Require SignalRoute PeakSpectrum GuardRank GuardCover.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Lemma low u : vlevel_wf 2 u ->
  (GuardRank.rank 1 0 (game 1 0 u) <-> val [] u=0 /\ val [1] u<=3).
Proof.
  intro wf. unfold game. rewrite (@GuardRank.reach 1 0 u wf),GuardCover.sufficient.
  split.
  - intros [zero [ys [m [le _]]]]. change (In ys [[1]]) in m.
    destruct m as [<-|[]]. now split.
  - intros [zero le]. split;[assumption|]. exists [1].
    split;[now left|]. split;[exact le|exact (le_n 4)].
Qed.

Lemma escape_test u : vlevel_wf 2 u -> val [] u=0 -> val [1] u<=3 ->
  (escape 1 0 u <-> val [1] u=0 \/ val [1;4] u<4).
Proof.
  intros wf zero le. unfold escape. rewrite (@SignalRoute.exact 1 0 u wf zero).
  assert (cost : val (SignalRoute.line 1 0 0 0) u<4).
  { rewrite SignalRoute.top_base. change (val [1] u<4). lia. }
  pose proof (@SignalRoute.ray_test 1 0 0 u 4 cost) as line.
  split.
  - intros [[i [lt hit]]|[i [lt hit]]].
    + replace i with 0 in hit by lia. now left.
    + replace i with 0 in hit by lia. right. now apply line.
  - intros [off|small].
    + left. exists 0. split;[lia|exact off].
    + right. exists 0. split;[lia|now apply line].
Qed.

Lemma high u : val [1] u=0 \/ val [1;4] u<4 -> hit 1 0 u 4.
Proof.
  intros [off|small].
  - exists [5]. split.
    + assert (zero : val [5] u=0)
        by exact (proj1 (@SignalRoute.axis_test u 0 5 ltac:(lia)) off).
      lia.
    + exact (SignalRoute.pays_axis (h:=1) (k:=0) (i:=0) 5 ltac:(lia)).
  - pose proof (@SignalRoute.local 1 0 0 u 4 small) as flat.
    exists (SignalRoute.line 1 0 0 5). split.
    + rewrite (flat 5),<-(flat 4). exact (Nat.lt_le_incl _ _ small).
    + exact (SignalRoute.pays_line 1 0 0 5).
Qed.

Theorem three u : vlevel_wf 2 u ->
  (collapsed (game 1 0 u) <->
    val [] u=0 /\ val [1] u<=3 /\ (val [1] u=0 \/ val [1;4] u<4)).
Proof.
  intro wf. unfold game. rewrite (@PeakSpectrum.total 1 0 u wf),(@top_iff 1 0 u wf).
  fold (game 1 0 u). rewrite (low wf). split.
  - intros [[[z p] _] e]. split;[exact z|]. split;[exact p|].
    now apply (escape_test wf z p).
  - intros [z [p e]]. split;[split;[auto|now apply high]|].
    now apply (escape_test wf z p).
Qed.

Definition fixed h k :=
  exists qs (read:list nat->bool), forall u, vlevel_wf (width h k) u ->
    (read (answer qs u)=true <-> collapsed (game h k u)).

Theorem boundary h k : 0<h -> (fixed h k <-> h=1 /\ k=0).
Proof.
  intro pos. split.
  - intros [qs [read ok]]. destruct (le_dec (h+k) 1);[lia|].
    exfalso. apply (proj2 (@impossible h k qs pos ltac:(lia))).
    exists (fun xs=>read xs=true). intros u wf _. exact (ok u wf).
  - intros [-> ->]. exists [[];[1];[1;4]], (fun xs =>
      match xs with
      | [x;y;z] => (x=?0) && (y<=?3) && ((y=?0) || (z<?4))
      | _ => false
      end).
    intros u wf. rewrite (three wf). cbn [answer map].
    rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Nat.leb_le,Nat.ltb_lt. tauto.
Qed.

Print Assumptions low.
Print Assumptions escape_test.
Print Assumptions high.
Print Assumptions three.
Print Assumptions boundary.
