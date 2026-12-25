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
From Joint Require WinnerPeak WinnerCount PeakBatch DepthFloor SupportLadder PeakRepair.
From Joint Require Import WinnerPeak.

Local Abbreviation b h := (S (width h 1)).
Local Abbreviation c h := (S (S (width h 1))).
Local Abbreviation t h := (VLParam (h+1)).
Local Abbreviation y h := (outside h 1).
Local Abbreviation inc := DeepPoint.add.
Local Abbreviation full h := (repeat true h).
Local Abbreviation p h := (GuardLimit.point h).

From Joint Require Import OneBox.

Lemma impossible h : 0<h ->
  ~total h 1 (box h (c h) (reference h) (layer h)).
Proof.
  intro pos. destruct (basic h 0) as (r & _ & _ & _ & l).
  intro yes. apply (@FilterHit.classify h 1 _ (@form h (c h) _ _ r l)) in yes
    as (_ & _ & (x & le & hi) & _).
  unfold box in le. cbn [vlevel_eval] in le. rewrite DeepPoint.raised in le.
  assert (off:val x (y h)=0) by (unfold vlevel_imax_nat in le;destruct (val x (y h));lia).
  destruct (@PeakBatch.cases h 1 x hi) as [[all loud]|big].
  - pose proof (proj1 (proj1 (SupportWeight.signal h x (layer h)) all)) as lg.
    unfold layer in lg at 1. cbn [vlevel_eval] in lg.
    unfold vlevel_imax_nat in lg. destruct (nth (h+1) x 0);lia.
  - rewrite off in big. cbn [Nat.eqb] in big. lia.
Qed.

Lemma possible h i : 0<h -> In i (positions (full h)) ->
  total h 1 (box h (c h) (reduced h i) (layer h)).
Proof.
  intros pos mem. destruct (basic h i) as (_ & e & _ & _ & l).
  apply close;[assumption|now apply form|intro x;apply WinnerErase.falls|apply capped|].
  right. destruct (@PeakRepair.paid h (c h) (full h) i ltac:(unfold width;lia)
    (repeat_length true h) mem) as (len & _ & loud & cost & top).
  set (x:=GuardFocus.probe (c h) (full h) i) in *.
  exists x. split.
  - pose proof (WindowGuard.cap h x (layer h)) as bound.
    assert (cap:val x (layer h)<=c h).
    { unfold layer. cbn [vlevel_eval]. rewrite nth_overflow by lia.
      cbn [vlevel_imax_nat]. rewrite strat_numeral_eval. lia. }
    unfold box,reduced. cbn [vlevel_eval]. rewrite (@MarkerRepair.short h 1 x ltac:(lia)).
    cbn [vlevel_imax_nat]. lia.
  - unfold out. cbn [vlevel_eval]. lia.
Qed.

Definition unique h i x := val x (other h i)<val x (peak h).
Theorem probe h D qs read i : 0<h -> c h<=D -> works h 1 D qs read ->
  In i (positions (full h)) ->
  exists x,In x qs /\ code h x=full h /\ nth (h+1) x 0=0 /\ 1<val x (peak h) /\ unique h i x.
Proof.
  intros pos deep ok mem. destruct (basic h i) as (r & e & _ & _ & l).
  assert (dp:depth (layer h)<=c h) by
    (unfold layer;cbn [depth];rewrite numeral,price;unfold width;lia).
  destruct (@DeepLower.distinguish h 1 D qs read _ _ ok
    (@form h (c h) _ _ e l) (@form h (c h) _ _ r l)
    ltac:(eapply Nat.le_trans;[apply height|exact deep];try lia;unfold reduced;
      rewrite DepthFloor.edited;unfold width;lia)
    ltac:(eapply Nat.le_trans;[apply height|exact deep];try lia;rewrite price;unfold width;lia)
    (@possible h i pos mem) (impossible pos)) as (x & m & diff).
  unfold box,reduced in diff. cbn [vlevel_eval] in diff.
  assert (change:val x (edit h (full h) i)<>val x (reference h)) by congruence.
  apply changed_iff in change as [all win].
  pose proof (proj1 (proj1 (SupportWeight.signal h x (layer h)) all)) as lg.
  assert (smaller:val x (layer h)<val x (reference h))
    by (pose proof (WinnerErase.falls h (full h) i x);lia).
  exists x. split;[assumption|]. split;[assumption|].
  unfold layer in smaller. cbn [vlevel_eval] in smaller. rewrite strat_numeral_eval in smaller.
  split;[unfold vlevel_imax_nat in smaller;destruct (nth (h+1) x 0);lia|].
  split;[|exact win].
  rewrite WinnerFocus.payment in smaller by lia.
  pose proof (proj1 (SupportWeight.sizes (code h x))). rewrite code_length in H.
  unfold width in smaller. lia.
Qed.

Print Assumptions impossible.
Print Assumptions possible.
Print Assumptions probe.
