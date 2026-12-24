(** A depth-D pair that hides dependence on the signal until D+2.
    Both inputs pay the signal on every live outside route. On the
    full marker route the first marker contributes at least one,
    in addition to the D successors. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum SupportWeight WinnerErase WinnerFocus WindowCount WindowGuard
  WindowWorld BlindRowMachine MarkerWorld PeakCuts HiddenModel HiddenCount.
From Joint Require SignalRoute PeakSpectrum GuardSignal GuardLimit PeakStatic
  PeakMachine RidgeGate DepthSmall DepthTotal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation numbers := PeakMachine.numbers.
Local Abbreviation escape := PeakStatic.escape.
Local Abbreviation answer := PeakStatic.answer.

Definition free h k D :=
  VLMax (VLMax (peak (h+k)) (VLIMax (VLParam (h+k)) (outside h k)))
        (gate h (RidgeGate.raise_first D)).
Definition charged h k D := VLMax (free h k D) (gate h (VLParam (h+k))).

Lemma scoped h k D :
  vlevel_wf (width h k) (free h k D) /\ vlevel_wf (width h k) (charged h k D).
Proof.
  destruct (PeakStatic.scoped h k 0) as [[left _] [_ right]].
  assert (first : vlevel_wf (width h k) (RidgeGate.raise_first D)).
  { induction D;[exact (Nat.lt_0_succ _)|assumption]. }
  assert (ok : vlevel_wf (width h k) (free h k D)).
  { split;[assumption|]. exact (proj2 (proj2
      (@formed (width h k) h _ ltac:(unfold width;lia) first))). }
  exact (conj ok (conj ok right)).
Qed.

Lemma depths h k D : depth (free h k D)=D /\ depth (charged h k D)=D.
Proof.
  unfold charged,free. cbn [depth]. rewrite !peak0,!gates,RidgeGate.first_depth,outer0.
  cbn [depth]. lia.
Qed.

(** All separating rows, with no restriction on length or ordinary
    coordinate sizes. *)
Definition separates h k D xs :=
  code h xs=repeat true h /\ val xs (outside h k)=0 /\
  val xs (peak (h+k))<nth (h+k) xs 0 /\ D+nth 0 xs 0<nth (h+k) xs 0.

Theorem region h k D xs :
  (val xs (free h k D)<>val xs (charged h k D) <-> separates h k D xs).
Proof.
  pose proof (@peak_le h (h+k) xs ltac:(lia)).
  pose proof (WindowGuard.cap h xs (RidgeGate.raise_first D)) as bound.
  rewrite RidgeGate.first_eval in bound.
  pose proof (WindowGuard.cap h xs (VLParam (h+k))) as wire.
  cbn [vlevel_eval] in wire.
  unfold charged,free,separates. cbn [vlevel_eval].
  destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [full|away].
  - pose proof (proj1 (proj1 (signal h xs (RidgeGate.raise_first D)) full)) as raised.
    rewrite RidgeGate.first_eval in raised.
    pose proof (proj1 (proj1 (signal h xs (VLParam (h+k))) full)) as live.
    cbn [vlevel_eval] in live. unfold vlevel_imax_nat.
    destruct (val xs (outside h k));intuition lia.
  - pose proof (proj2 (signal h xs (VLParam (h+k))) away). intuition lia.
Qed.

Lemma necessary h k D xs : 0<h -> separates h k D xs -> S (S D)<=nth (h+k) xs 0.
Proof.
  intros pos [full [_ [_ lit]]]. pose proof (proj1 (GuardLimit.full h xs) full 0 pos). lia.
Qed.

Theorem hidden h k D xs : 0<h -> nth (h+k) xs 0<=S D ->
  val xs (free h k D)=val xs (charged h k D).
Proof.
  intros pos low. destruct (Nat.eq_dec (val xs (free h k D)) (val xs (charged h k D)))
    as [eq|diff];[assumption|]. apply region in diff. pose proof (necessary pos diff). lia.
Qed.

Lemma ray_cost h k D t : 0<h ->
  val (SignalRoute.line h k k t) (free h k D)=S D /\
  val (SignalRoute.line h k k t) (charged h k D)=Nat.max (S D) t.
Proof.
  intro pos. set (xs:=SignalRoute.line h k k t).
  assert (bound : val xs (peak (h+k))<=1).
  { apply SignalRoute.peak_cap. intros i lt. unfold xs.
    rewrite SignalRoute.last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia. }
  assert (quiet : val xs (outside h k)=0).
  { apply GuardSignal.outside_zero. intros i span. unfold xs.
    rewrite SignalRoute.last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia. }
  assert (one:forall i,i<h -> nth i xs 0=1).
  { intros i lt. unfold xs. rewrite SignalRoute.last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h);lia. }
  assert (full:code h xs=repeat true h).
  { apply GuardLimit.full. intros i lt. rewrite one by assumption. lia. }
  pose proof (@peak_le h (h+k) xs ltac:(lia)).
  pose proof (WindowGuard.cap h xs (RidgeGate.raise_first D)) as a.
  pose proof (proj1 (proj1 (signal h xs (RidgeGate.raise_first D)) full)) as b.
  rewrite RidgeGate.first_eval,(one 0 pos) in a,b.
  pose proof (WindowGuard.cap h xs (VLParam (h+k))) as c.
  pose proof (proj1 (proj1 (signal h xs (VLParam (h+k))) full)) as d.
  assert (endpt:nth (h+k) xs 0=t) by apply SignalRoute.endpt.
  cbn [vlevel_eval] in c,d.
  unfold charged,free. cbn [vlevel_eval]. rewrite quiet. cbn [vlevel_imax_nat]. lia.
Qed.

Theorem exact_height h k D t : 0<h ->
  (separates h k D (SignalRoute.line h k k t) <-> S (S D)<=t).
Proof.
  intro pos. rewrite <-region. destruct (@ray_cost h k D t pos) as [x y].
  rewrite x,y. lia.
Qed.

Lemma ranks h k D : 0<h -> 1<h+k ->
  numbers h k (free h k D) /\ numbers h k (charged h k D).
Proof.
  intros pos two. destruct (scoped h k D) as [wf wg].
  assert (both : forall t, val (SignalRoute.spike 1 t) (charged h k D)<=t).
  { intro t. set (xs:=SignalRoute.spike 1 t).
    assert (off : code h xs<>repeat true h).
    { intro full. pose proof (proj1 (GuardLimit.full h xs) full 0 pos) as hit.
      unfold xs in hit. rewrite SignalRoute.slot in hit. exact (Nat.lt_irrefl _ hit). }
    assert (bound : val xs (peak (h+k))<=t).
    { apply SignalRoute.peak_cap. intros i _. unfold xs. rewrite SignalRoute.slot.
      destruct (i=?1);lia. }
    assert (low : nth (h+k) xs 0=0).
    { unfold xs. rewrite SignalRoute.slot. destruct (Nat.eqb_spec (h+k) 1);lia. }
    pose proof (@outside_le h k (h+k) xs (le_n _)).
    pose proof (@peak_le h (h+k) xs ltac:(lia)).
    pose proof (proj2 (SupportWeight.signal h xs (RidgeGate.raise_first D)) off).
    pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) off).
    unfold charged,free. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val xs (outside h k));lia. }
  split;[apply (@PeakStatic.every h k 1 _ two wf)|exact (@PeakStatic.every h k 1 _ two wg both)].
  intro t. specialize (both t). unfold charged in both. cbn [vlevel_eval] in both. lia.
Qed.

Lemma open_ray h k D : 0<h -> escape h k (free h k D).
Proof.
  intro pos. assert (route:SignalRoute.route h k k (free h k D)).
  { apply SignalRoute.constant. intro t. now rewrite (proj1 (@ray_cost h k D t pos)),
      (proj1 (@ray_cost h k D 0 pos)). }
  exists nameF,(out h k). eexists. split;[now left|exact (@SignalRoute.line_gap h k (free h k D) k route)].
Qed.

Lemma sealed h k D : ~escape h k (charged h k D).
Proof.
  intros (n & v & xs & [eq|[]] & diff). injection eq as <- <-.
  apply (@PeakStatic.sealed h k 0). exists nameF,(out h k),xs. split;[now left|].
  assert (le:val xs (gate h (strat_numeral 0))<=val xs (gate h (RidgeGate.raise_first D))).
  { apply RidgeGate.monotone. rewrite strat_numeral_eval. lia. }
  unfold gap,charged,free,PeakStatic.charged,PeakStatic.free in *. cbn [vlevel_eval] in *. lia.
Qed.

Theorem different h k D : 0<h -> 1<h+k ->
  total h k (free h k D) /\ ~total h k (charged h k D).
Proof.
  intros pos two. destruct (scoped h k D) as [wf wg].
  unfold total. rewrite (@PeakSpectrum.total h k _ wf),(@PeakSpectrum.total h k _ wg).
  split.
  - split;[apply (@PeakSpectrum.all h k _ wf)|now apply open_ray].
    exact (proj1 (@ranks h k D pos two)).
  - intros [_ hit]. exact (@sealed h k D hit).
Qed.

Print Assumptions scoped.
Print Assumptions depths.
Print Assumptions region.
Print Assumptions necessary.
Print Assumptions hidden.
Print Assumptions ray_cost.
Print Assumptions exact_height.
Print Assumptions ranks.
Print Assumptions open_ray.
Print Assumptions sealed.
Print Assumptions different.
