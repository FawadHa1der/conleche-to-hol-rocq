From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum SupportWeight WinnerErase WinnerFocus WindowCount WindowGuard
  WindowWorld BlindRowMachine MarkerWorld PeakCuts HiddenModel HiddenCount
  SignalRoute FlatList.
From Joint Require PeakStatic PeakMachine RidgeGate FilterHit GuardDrop GuardLimit MarkerRepair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation low h k := (S (width h k)).
Local Abbreviation high h k := (S (S (width h k))).

From Joint Require DeepPoint DeepLower FlatPrice HeightPair SignalExact SignalCap MarkerSplit.
From Joint Require Import JointFlatList WinnerHeight.

(** Two independent full-marker prices before the delayed line. *)
From Joint Require PeakBatch GuardCover.

(** Gate both outside coordinates by their maximum. Two prices on
    the remaining marker face are forced in addition to the origin
    and the delayed line. *)
Definition X := VLParam 0.
Definition Y := VLMax (VLParam 1) (VLParam 2).
Definition T := VLParam 3.
Definition m := VLMax.
Definition gateX u := VLIMax u X.
Definition gateY u := VLIMax u Y.
Local Abbreviation add := DeepPoint.add.
Definition cheap := m (gateX (m (add 4 X) T)) (gateY (add 5 Y)).
Definition costly := m cheap (gateX (add 6 VLZero)).
Definition small := m (gateX (m (m (add 1 X) (add 5 VLZero)) T))
                      (gateY (m (add 6 Y) (add 2 X))).
Definition large := m small (gateX (add 2 X)).

Lemma good : total 1 2 cheap /\ total 1 2 small.
Proof.
  split;apply FilterHit.classify;try (vm_compute;repeat split;lia).
  - split;[reflexivity|]. split;[exists [1];vm_compute;split;lia|].
    split;[exists [0;1;0;7];vm_compute;split;lia|].
    right;exists 0;vm_compute;split;lia.
  - split;[reflexivity|]. split;[exists [1];vm_compute;split;lia|].
    split;[exists [5];vm_compute;split;lia|].
    right;exists 0;vm_compute;split;lia.
Qed.

Lemma bad : ~total 1 2 costly /\ ~total 1 2 large.
Proof.
  split;intro yes.
  - apply FilterHit.classify in yes as (_ & low & _);[|vm_compute;repeat split;lia].
    apply GuardCover.sufficient in low as (r & mem & le & _).
    vm_compute in mem. repeat destruct mem as [<-|mem];try contradiction;vm_compute in le;lia.
  - apply FilterHit.classify in yes as (_ & _ & hi & _);[|vm_compute;repeat split;lia].
    apply PeakBatch.sufficient in hi as (r & mem & le & _).
    vm_compute in mem. repeat destruct mem as [<-|mem];try contradiction;vm_compute in le;lia.
Qed.

Lemma near xs : val xs cheap<>val xs costly ->
  nth 0 xs 0=1 /\ nth 1 xs 0=0 /\ nth 2 xs 0=0 /\ nth 3 xs 0<6.
Proof.
  unfold costly,cheap,gateX,gateY,m,X,Y,T. cbn [vlevel_eval].
  rewrite !DeepPoint.raised. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth 0 xs 0),(Nat.max (nth 1 xs 0) (nth 2 xs 0)) eqn:e;lia.
Qed.
Lemma far xs : val xs small<>val xs large ->
  3<nth 0 xs 0 /\ nth 1 xs 0=0 /\ nth 2 xs 0=0 /\ nth 3 xs 0<nth 0 xs 0+2.
Proof.
  unfold large,small,gateX,gateY,m,X,Y,T. cbn [vlevel_eval].
  rewrite !DeepPoint.raised. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth 0 xs 0),(Nat.max (nth 1 xs 0) (nth 2 xs 0)) eqn:e;lia.
Qed.

Definition absent (r:list nat):=(nth 1 r 0 =?0) && (nth 2 r 0 =?0).

Theorem four D qs read : 6<=D -> works 1 2 D qs read ->
  4<=length (filter absent qs).
Proof.
  intros deep ok.
  destruct (@DeepLower.distinguish 1 2 D qs read cheap costly ok
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia) (proj1 good) (proj1 bad)) as (x & mx & dx).
  destruct (@DeepLower.distinguish 1 2 D qs read small large ok
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia) (proj2 good) (proj2 bad)) as (y & my & dy).
  apply near in dx as (x0 & x1 & x2 & x3). apply far in dy as (y0 & y1 & y2 & y3).
  destruct (@DeepLower.high_line 1 2 D qs read ltac:(lia) ltac:(lia) ok)
    as (p & mp & full & off & _ & highp).
  assert (p0:0<nth 0 p 0) by exact (proj1 (GuardLimit.full 1 p) full 0 ltac:(lia)).
  change (D+nth 0 p 0<nth 3 p 0) in highp.
  cbn [outside Nat.add vlevel_eval] in off.
  destruct (@FlatPrice.origin 1 2 D qs read ltac:(lia) ok) as (z & mz & zero).
  change (Nat.max (Nat.max (Nat.max 0 (nth 0 z 0)) (nth 1 z 0)) (nth 2 z 0)=0) in zero.
  change (length [x;y;p;z]<=length (filter absent qs)). apply NoDup_incl_length.
  - repeat constructor;cbn [In];intros H;repeat destruct H as [H|H];try contradiction;
      try (subst;lia).
  - intros q mem. apply filter_In. split.
    + destruct mem as [<-|[<-|[<-|[<-|[]]]]];assumption.
    + unfold absent. rewrite andb_true_iff,!Nat.eqb_eq.
      destruct mem as [<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Print Assumptions good.
Print Assumptions bad.
Print Assumptions near.
Print Assumptions far.
Print Assumptions four.
