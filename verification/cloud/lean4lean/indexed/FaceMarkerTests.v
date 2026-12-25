(** The cheap full-mask price and the high strict winner tests use
    the same outside charge. On a live outside coordinate, it hides
    the price change and dominates every marker winner payment. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratClosed SharedLevel SupportWeight WinnerErase
  WinnerFocus WinnerPeak WindowCount WindowGuard MarkerWorld PeakCuts FlatList
  FaceMarkerBox.
From Joint Require PeakMachine FilterHit GuardDrop GuardFocus MarkerRepair
  DeepPoint DeepLower DepthFloor PeakBatch PeakRepair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation b h k := (S (width h k)).
Local Abbreviation c h k := (S (S (width h k))).
Local Abbreviation y h k := (outside h k).
Local Abbreviation full h := (repeat true h).

Lemma price_pair h k D qs read : 0<h -> 0<k -> c h k<=D -> works h k D qs read ->
  exists x, In x qs /\ code h x=full h /\ nth (h+k) x 0<=D+nth 0 x 0 /\ val x (peak h)<=1 /\ val x (y h k)=0.
Proof.
  intros pos ext deep ok.
  destruct (basic h k 0) as (r & _ & l & s & _).
  pose proof (@form h k (b h k) _ _ r l) as wf.
  pose proof (@form h k (b h k) _ _ r s) as wg.
  assert (yes:total h k (box h k (b h k) (reference h) (lock h k))).
  { apply close;auto using Nat.le_refl. exact (proj1 (capped h k)). }
  assert (no:~total h k (box h k (b h k) (reference h) (seal h k))).
  { intro bad. apply (@FilterHit.classify h k _ wg) in bad as (_ & (x & le & hi) & _).
    unfold box in le. cbn [vlevel_eval] in le. rewrite DeepPoint.raised in le. cbn [vlevel_eval] in le.
    assert (off:val x (y h k)=0) by (unfold vlevel_imax_nat in le;destruct (val x (y h k));lia).
    destruct (list_eq_dec Bool.bool_dec (code h x) (full h)) as [all|miss].
    - pose proof (proj1 (proj1 (SupportWeight.signal h x (seal h k)) all)) as bound.
      unfold seal in bound at 1. cbn [vlevel_eval] in bound. rewrite strat_numeral_eval in bound. lia.
    - rewrite (@PeakCuts.part h k x miss) in hi. unfold GuardDrop.drop in hi.
      cbn [vlevel_eval] in hi. rewrite off in hi. cbn [vlevel_imax_nat] in hi. lia. }
  assert (dp:depth (lock h k)<=c h k).
  { unfold lock. cbn [depth]. rewrite DeepPoint.height,peak0. lia. }
  destruct (@DeepLower.distinguish h k D qs read _ _ ok wf wg
    ltac:(eapply Nat.le_trans;[apply height|exact deep];auto;rewrite price;unfold width;lia)
    ltac:(eapply Nat.le_trans;[apply height|exact deep];try lia;[rewrite price;unfold width;lia|
        unfold seal;cbn [depth];rewrite numeral;lia]) yes no) as (x & mem & diff).
  exists x. split;[assumption|].
  unfold box in diff. cbn [vlevel_eval] in diff.
  assert (all:code h x=full h).
  { destruct (list_eq_dec Bool.bool_dec (code h x) (full h)) as [ok'|miss];[exact ok'|].
    rewrite (@WindowGuard.closed h x (lock h k) (seal h k) miss) in diff;contradiction. }
  split;[exact all|].
  assert (lt:val x (lock h k)<c h k).
  { apply Nat.nle_gt. intro le.
    assert (eq:val x (gate h (lock h k))=val x (gate h (seal h k))).
    { pose proof (WindowGuard.cap h x (lock h k)).
      pose proof (WindowGuard.cap h x (seal h k)).
      pose proof (proj1 (proj1 (SupportWeight.signal h x (seal h k)) all)).
      pose proof (proj1 (proj1 (SupportWeight.signal h x (lock h k)) all)).
      assert (v:val x (seal h k)=val x (lock h k)).
      { unfold seal. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia. }
      assert (q:val x (peak h)<=val x (lock h k)).
      { unfold lock. cbn [vlevel_eval]. rewrite DeepPoint.raised. lia. }
      lia. }
    congruence. }
  pose proof (WindowGuard.cap h x (lock h k)) as from_lock.
  pose proof (WindowGuard.cap h x (seal h k)) as from_seal.
  pose proof (proj1 (proj1 (SupportWeight.signal h x (seal h k)) all)) as raised.
  assert (price:val x (seal h k)=c h k).
  { unfold seal. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia. }
  unfold lock in lt. cbn [vlevel_eval] in lt. rewrite DeepPoint.raised in lt.
  split;[lia|]. split;[lia|].
  rewrite DeepPoint.raised in diff. cbn [vlevel_eval] in diff.
  assert (low:val x (lock h k)<c h k).
  { unfold lock. cbn [vlevel_eval]. rewrite DeepPoint.raised. lia. }
  unfold vlevel_imax_nat in diff. destruct (val x (y h k));lia.
Qed.

Lemma impossible h k : 0<h ->
  ~total h k (box h k (c h k) (reference h) (layer h k)).
Proof.
  intro pos. destruct (basic h k 0) as (r & _ & _ & _ & l).
  intro yes. apply (@FilterHit.classify h k _ (@form h k (c h k) _ _ r l)) in yes
    as (_ & _ & (x & le & hi) & _).
  unfold box in le. cbn [vlevel_eval] in le. rewrite DeepPoint.raised in le. cbn [vlevel_eval] in le.
  assert (off:val x (y h k)=0) by (unfold vlevel_imax_nat in le;destruct (val x (y h k));lia).
  destruct (@PeakBatch.cases h k x hi) as [[all loud]|big].
  - pose proof (proj1 (proj1 (SupportWeight.signal h x (layer h k)) all)) as lg.
    unfold layer in lg at 1. cbn [vlevel_eval] in lg.
    unfold vlevel_imax_nat in lg. destruct (nth (h+k) x 0);lia.
  - rewrite off in big. cbn [Nat.eqb] in big. lia.
Qed.

Lemma possible h k i : 0<h -> 0<k -> In i (positions (full h)) ->
  total h k (box h k (c h k) (reduced h i) (layer h k)).
Proof.
  intros pos ext mem. destruct (basic h k i) as (_ & e & _ & _ & l).
  apply close;[assumption|assumption|now apply form|intro x;apply WinnerErase.falls|apply capped|].
  right. destruct (@PeakRepair.paid h (c h k) (full h) i ltac:(unfold width;lia)
    (repeat_length true h) mem) as (len & _ & loud & cost & top).
  set (x:=GuardFocus.probe (c h k) (full h) i) in *.
  exists x. split.
  - pose proof (WindowGuard.cap h x (layer h k)) as bound.
    assert (cap:val x (layer h k)<=c h k).
    { unfold layer. cbn [vlevel_eval]. rewrite nth_overflow by lia.
      cbn [vlevel_imax_nat]. rewrite strat_numeral_eval. lia. }
    unfold box,reduced. cbn [vlevel_eval]. rewrite (@MarkerRepair.short h k x ltac:(lia)).
    cbn [vlevel_imax_nat]. lia.
  - unfold out. cbn [vlevel_eval]. lia.
Qed.

Definition unique h i x := val x (other h i)<val x (peak h).
Theorem probe h k D qs read i : 0<h -> 0<k -> c h k<=D -> works h k D qs read ->
  In i (positions (full h)) ->
  exists x,In x qs /\ code h x=full h /\ nth (h+k) x 0=0 /\ 1<val x (peak h) /\ unique h i x /\ val x (y h k)=0.
Proof.
  intros pos ext deep ok mem. destruct (basic h k i) as (r & e & _ & _ & l).
  assert (dp:depth (layer h k)<=c h k) by
    (unfold layer;cbn [depth];rewrite numeral,price;unfold width;lia).
  destruct (@DeepLower.distinguish h k D qs read _ _ ok
    (@form h k (c h k) _ _ e l) (@form h k (c h k) _ _ r l)
    ltac:(eapply Nat.le_trans;[apply height|exact deep];try lia;unfold reduced;
      rewrite DepthFloor.edited;unfold width;lia)
    ltac:(eapply Nat.le_trans;[apply height|exact deep];try lia;rewrite price;unfold width;lia)
    (@possible h k i pos ext mem) (@impossible h k pos)) as (x & m & diff).
  unfold box,reduced in diff. cbn [vlevel_eval] in diff.
  assert (change:val x (edit h (full h) i)<>val x (reference h)) by congruence.
  apply changed_iff in change as [all win].
  pose proof (proj1 (proj1 (SupportWeight.signal h x (layer h k)) all)) as lg.
  assert (smaller:val x (layer h k)<val x (reference h))
    by (pose proof (WinnerErase.falls h (full h) i x);lia).
  exists x. split;[assumption|]. split;[assumption|].
  unfold layer in smaller. cbn [vlevel_eval] in smaller. rewrite strat_numeral_eval in smaller.
  split;[unfold vlevel_imax_nat in smaller;destruct (nth (h+k) x 0);lia|].
  assert (size:val x (reference h)=S (val x (peak h)+weight (code h x))).
  { apply WinnerFocus.payment. lia. }
  pose proof (proj1 (SupportWeight.sizes (code h x))). rewrite code_length in H.
  split;[unfold width in smaller;lia|]. split;[exact win|].
  rewrite !DeepPoint.raised in diff. cbn [vlevel_eval] in diff.
  pose proof (WinnerErase.falls h (full h) i x).
  unfold vlevel_imax_nat in diff. destruct (val x (y h k));unfold width in *;lia.
Qed.

Print Assumptions price_pair.
Print Assumptions impossible.
Print Assumptions possible.
Print Assumptions probe.
