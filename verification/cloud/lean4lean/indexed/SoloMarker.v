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
Definition X := VLParam 0.
Definition Y := VLParam 1.
Definition T := VLParam 2.
Definition m := VLMax.
Definition gateX u := VLIMax u X.
Definition gateY u := VLIMax u Y.
Local Abbreviation add := DeepPoint.add.
Definition cheap := m (gateX (m (add 3 X) T)) (gateY (add 4 Y)).
Definition costly := m cheap (gateX (add 5 VLZero)).
Definition small := m (gateX (m (m (add 1 X) (add 4 VLZero)) T))
                      (gateY (m (add 5 Y) (add 2 X))).
Definition large := m small (gateX (add 2 X)).

Lemma quiet xs : nth 1 xs 0=0 ->
  val xs (out 1 1) <=
    Nat.max 4 (if nth 0 xs 0=?0 then 0
               else Nat.max 5 (Nat.max (nth 0 xs 0 + 2) (nth 2 xs 0))).
Proof.
  intro off. unfold out,WindowWorld.out,WindowWorld.base,WindowWorld.wrap,WindowWorld.floor,
    reference. cbn [vlevel_eval]. rewrite !SupportLadder.price.
  cbn [Nat.add outside gate vlevel_eval peak code weight]. rewrite off.
  rewrite !Nat.max_0_l. change (val xs (strat_numeral (S (width 1 1)))) with 4.
  change (val xs (strat_numeral (S (S (width 1 1))))) with 5.
  unfold vlevel_imax_nat. destruct (nth 0 xs 0);cbn [Nat.ltb Nat.leb Nat.eqb];lia.
Qed.

Lemma good : total 1 1 cheap /\ total 1 1 small.
Proof.
  split;apply FilterHit.classify;try (vm_compute;repeat split;lia).
  - split;[reflexivity|]. split;[exists [1];vm_compute;split;lia|].
    split;[exists [0;1;6];vm_compute;split;lia|].
    right;exists 0;vm_compute;split;lia.
  - split;[reflexivity|]. split;[exists [1];vm_compute;split;lia|].
    split;[exists [4];vm_compute;split;lia|].
    right;exists 0;vm_compute;split;lia.
Qed.

Lemma bad : ~total 1 1 costly /\ ~total 1 1 large.
Proof.
  split;intro yes.
  - apply FilterHit.classify in yes as (_ & (xs & le & hi) & _);[|vm_compute;repeat split;lia].
    change (val xs costly<=4) in le. change (4<val xs (out 1 1)) in hi.
    unfold costly,cheap,gateX,gateY,m,X,Y,T in le.
    cbn [vlevel_eval] in le. rewrite !DeepPoint.raised in le. cbn [vlevel_eval] in le.
    unfold vlevel_imax_nat in le.
    destruct (nth 1 xs 0) eqn:y;[|lia]. pose proof (@quiet xs y) as cap.
    destruct (nth 0 xs 0);cbn [Nat.eqb] in cap;lia.
  - apply FilterHit.classify in yes as (_ & _ & (xs & le & hi) & _);[|vm_compute;repeat split;lia].
    change (val xs large<=5) in le. change (5<val xs (out 1 1)) in hi.
    unfold large,small,gateX,gateY,m,X,Y,T in le.
    cbn [vlevel_eval] in le. rewrite !DeepPoint.raised in le. cbn [vlevel_eval] in le.
    unfold vlevel_imax_nat in le.
    destruct (nth 1 xs 0) eqn:y;[|lia]. pose proof (@quiet xs y) as cap.
    destruct (nth 0 xs 0);cbn [Nat.eqb] in cap;lia.
Qed.

Lemma near xs : val xs cheap<>val xs costly ->
  nth 0 xs 0=1 /\ nth 1 xs 0=0 /\ nth 2 xs 0<5.
Proof.
  unfold costly,cheap,gateX,gateY,m,X,Y,T. cbn [vlevel_eval].
  rewrite !DeepPoint.raised. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth 0 xs 0),(nth 1 xs 0);lia.
Qed.
Lemma far xs : val xs small<>val xs large ->
  2<nth 0 xs 0 /\ nth 1 xs 0=0 /\ nth 2 xs 0<nth 0 xs 0+2.
Proof.
  unfold large,small,gateX,gateY,m,X,Y,T. cbn [vlevel_eval].
  rewrite !DeepPoint.raised. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth 0 xs 0),(nth 1 xs 0);lia.
Qed.

Theorem both D qs read : 5<=D -> works 1 1 D qs read ->
  (exists xs,In xs qs /\ nth 0 xs 0=1 /\ nth 1 xs 0=0 /\ nth 2 xs 0<5) /\
  (exists xs,In xs qs /\ 2<nth 0 xs 0 /\ nth 1 xs 0=0 /\ nth 2 xs 0<nth 0 xs 0+2).
Proof.
  intros deep ok. split.
  - destruct (@DeepLower.distinguish 1 1 D qs read cheap costly ok
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia) (proj1 good) (proj1 bad)) as (x & mem & diff).
    exists x. split;[assumption|now apply near].
  - destruct (@DeepLower.distinguish 1 1 D qs read small large ok
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia) (proj2 good) (proj2 bad)) as (x & mem & diff).
    exists x. split;[assumption|now apply far].
Qed.

Print Assumptions quiet.
Print Assumptions good.
Print Assumptions bad.
Print Assumptions near.
Print Assumptions far.
Print Assumptions both.
