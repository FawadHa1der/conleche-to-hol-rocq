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

Definition box h d r g := VLMax (VLMax r (gate h g)) (VLIMax (inc d (y h)) (y h)).
Definition lock h := VLMax (inc (width h 1) (peak h)) (t h).
Definition seal h := VLMax (lock h) (strat_numeral (c h)).
Definition layer h := VLMax (strat_numeral (b h)) (VLIMax (reference h) (t h)).
Definition reduced h i := edit h (full h) i.

Lemma form h d r g :
  vlevel_wf (width h 1) r -> vlevel_wf (width h 1) g -> vlevel_wf (width h 1) (box h d r g).
Proof.
  intros vr vg. pose proof (@outside_wf h 1 (width h 1) ltac:(unfold width;lia)) as out_ok.
  split;split;try assumption;[exact (proj2 (proj2 (@SupportWeight.formed (width h 1) h g
    ltac:(unfold width;lia) vg)))|now apply DeepPoint.valid].
Qed.

Lemma height h d r g : d<=c h -> depth r<=c h -> depth g<=c h -> depth (box h d r g)<=c h.
Proof.
  unfold box. cbn [depth]. rewrite DeepPoint.height,gates,outer0. lia.
Qed.

Lemma basic h i :
  vlevel_wf (width h 1) (reference h) /\ vlevel_wf (width h 1) (reduced h i) /\
  vlevel_wf (width h 1) (lock h) /\ vlevel_wf (width h 1) (seal h) /\
  vlevel_wf (width h 1) (layer h).
Proof.
  destruct (MarkerWorld.formed_all h 1 (full h) i)
    as [[[[z a] _] r] [[[[e _] _] _] [[_ f] [[_ [_ wire_ok]] _]]]].
  assert (wt:vlevel_wf (width h 1) (t h)) by (cbn [vlevel_wf];unfold width;lia).
  assert (wl:vlevel_wf (width h 1) (lock h)).
  { split;[apply DeepPoint.valid|assumption].
    exact (proj1 (@SupportWeight.formed (width h 1) h VLZero ltac:(unfold width;lia) I)). }
  split;[assumption|]. split;[exact f|]. split;[assumption|].
  split;split;try assumption;try apply WinnerHeight.numeral. now split.
Qed.

Lemma zero h d r g : 0<h -> (forall x,val x r<=val x (reference h)) ->
  val [] (box h d r g)=0.
Proof.
  intros pos le. specialize (le []).
  assert (off:val [] (peak h)=0).
  { apply Nat.le_antisymm;[apply peak_cap;intros;rewrite nth_overflow by (cbn;lia);lia|lia]. }
  assert (away:code h []<>full h).
  { intro all. pose proof (proj1 (GuardLimit.full h []) all 0 pos). exact (Nat.lt_irrefl _ H). }
  pose proof (proj2 (SupportWeight.signal h [] g) away).
  unfold reference in le. cbn [vlevel_eval] in le. rewrite off in le. cbn [vlevel_imax_nat] in le.
  unfold box. cbn [vlevel_eval]. rewrite (@MarkerRepair.short h 1 [] ltac:(cbn;lia)).
  cbn [vlevel_imax_nat]. lia.
Qed.

Lemma side_price h d r g n : 0<h -> (forall x,val x r<=val x (reference h)) ->
  val (line h 1 0 n) (box h d r g)=S d.
Proof.
  intros pos le. set (k:=1). assert (ext:0<k) by (unfold k;lia). set (x:=line h k 0 n).
  assert (none:val x (peak h)=0).
  { apply Nat.le_antisymm;[apply peak_cap|lia]. intros i lt. unfold x.
    rewrite side by assumption. destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+k));lia. }
  assert (once:val x (outside h k)=1).
  { pose proof (@outer_lower h k x 0 ext) as lo.
    assert (here:nth (h+0) x 0=1) by (unfold x;rewrite side,Nat.eqb_refl by assumption;reflexivity).
    pose proof (@outside_le h k (h+k) x (le_n _)) as outside_leq.
    assert (small:val x (peak (h+k))<=1).
    { apply peak_cap. intros i lt. unfold x. rewrite side by assumption.
      destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+k));lia. }
    lia. }
  assert (away:code h x<>repeat true h).
  { intro full. pose proof (proj1 (GuardLimit.full h x) full 0 pos).
    pose proof (@peak_lower h x 0 pos). lia. }
  pose proof (proj2 (SupportWeight.signal h x g) away).
  specialize (le x). unfold reference in le. cbn [vlevel_eval] in le.
  rewrite none in le. cbn [vlevel_imax_nat] in le.
  change (val x (box h d r g)=S d).
  unfold box. cbn [vlevel_eval]. rewrite DeepPoint.raised.
  unfold k in once. rewrite once. cbn [vlevel_imax_nat]. lia.
Qed.

Lemma point_cheap h d r g :
  (forall x,val x r<=val x (reference h)) -> val (p h) g<=b h ->
  PeakCuts.hit h 1 (box h d r g) (b h).
Proof.
  intros le cap. exists (p h). split;[|apply GuardLimit.high].
  specialize (le (p h)). pose proof (proj1 (GuardDrop.repair h 1)) as cheap.
  unfold GuardDrop.drop in cheap. cbn [vlevel_eval] in cheap.
  pose proof (WindowGuard.cap h (p h) g).
  pose proof (GuardDrop.covers h (p h)).
  unfold box. cbn [vlevel_eval].
  rewrite (@MarkerRepair.short h 1 (p h) ltac:(rewrite GuardLimit.point_eq,repeat_length;lia)).
  cbn [vlevel_imax_nat]. lia.
Qed.

Lemma close h d r g : 0<h -> vlevel_wf (width h 1) (box h d r g) ->
  (forall x,val x r<=val x (reference h)) -> val (p h) g<=b h ->
  (d=b h \/ PeakCuts.hit h 1 (box h d r g) (c h)) -> total h 1 (box h d r g).
Proof.
  intros pos wf le cap high.
  assert (free:route h 1 0 (box h d r g)).
  { apply constant. intro n. now rewrite !side_price by assumption. }
  apply (@FilterHit.classify h 1 _ wf).
  split;[now apply zero|]. split;[now apply point_cheap|]. split.
  - destruct high as [->|hit];[|assumption].
    apply (@FilterHit.route_hit h 1 _ _ 0 free). rewrite side_price by assumption. lia.
  - right;exists 0;auto.
Qed.

Lemma capped h : val (p h) (lock h)<=b h /\ val (p h) (layer h)<=b h.
Proof.
  assert (bound:val (p h) (peak h)<=1).
  { apply peak_cap. intros i lt. rewrite GuardLimit.unit by assumption. lia. }
  unfold lock,layer. cbn [vlevel_eval]. rewrite DeepPoint.raised,strat_numeral_eval.
  rewrite nth_overflow by (rewrite GuardLimit.point_eq,repeat_length;lia).
  cbn [vlevel_imax_nat]. lia.
Qed.

Print Assumptions form.
Print Assumptions height.
Print Assumptions basic.
Print Assumptions zero.
Print Assumptions side_price.
Print Assumptions point_cheap.
Print Assumptions close.
Print Assumptions capped.
