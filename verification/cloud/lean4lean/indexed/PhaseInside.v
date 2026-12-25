(** With no outside coordinate a one-marker tree only needs two
    adaptive queries, and a larger deep instance already has a
    fixed optimum. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight.
From Joint Require PeakStatic PeakMachine SignalTwo AtlasExact AtlasBounds
  RangeTotal SignalCap PhaseExact Phases PhaseSerial.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation cost := RangeTotal.cost.
Local Abbreviation height := SignalCap.cap.

Lemma static h k (P:VLevel->Prop) n H :
  AtlasExact.lists h k P n H -> PhaseExact.two h k P n H.
Proof.
  intros (xs & f & len & low & ok). exists [],(fun _=>xs),(fun _=>f).
  split;[constructor|]. split;[intro rs;split;[rewrite len;apply le_n|assumption]|exact ok].
Qed.

Lemma tiny D : Phases.two 1 0 D (cost 1 0 D) (height 1 0 D).
Proof.
  destruct (SignalTwo.simultaneous D) as [ok [_ [price _]]]. rewrite price.
  set (q:=height 1 0 D).
  assert (one:1<=q) by (change (1<=Nat.min (S (S D)) 4);lia).
  exists [[1;q]],(fun rs=>[if hd 0 rs<?q then [] else [1]]),
    (fun _ ss=>hd 0 ss=?0).
  split;[constructor;[constructor;[exact one|constructor;[apply le_n|constructor]]|constructor]|]. split.
  - intro rs. split;[apply le_n|]. constructor;[destruct (hd 0 rs<?q);[constructor|constructor;[exact one|constructor]]|constructor].
  - intros u wf dep. exact (ok u wf dep).
Qed.

Theorem inside h D n H (P:VLevel->Prop) : 0<h -> width h 0<D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  cost h 0 D<=n -> height h 0 D<=H -> PhaseExact.two h 0 P n H.
Proof.
  intros pos deep inc cap len low. destruct (Nat.eq_dec h 1) as [->|many].
  - rewrite (@PhaseExact.twice 1 0 D n H P inc cap).
    exact (PhaseSerial.two_grow len low (tiny D)).
  - apply static. rewrite (proj1 (@AtlasExact.spectrum h 0 D n H P inc cap)).
    unfold AtlasBounds.cost,RangeTotal.cost in *.
    rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),(proj2 (Nat.leb_gt D _ ) deep) in len |- *.
    rewrite
      (proj2 (Nat.eqb_neq h 1) many). now split.
Qed.

Print Assumptions static.
Print Assumptions tiny.
Print Assumptions inside.
