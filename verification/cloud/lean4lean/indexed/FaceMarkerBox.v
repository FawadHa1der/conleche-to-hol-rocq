(** Generalize the marker tests from one outside coordinate. The
    outside charge must dominate even an arbitrarily large marker.
    This forces distinguishing observations onto the marker face. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratClosed SharedLevel SupportWeight WinnerErase
  WindowCount WindowGuard PeakCuts SignalRoute.
From Joint Require PeakMachine FilterHit GuardDrop GuardLimit MarkerRepair
  DeepPoint MarkerWorld WinnerHeight.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation b h k := (S (width h k)).
Local Abbreviation c h k := (S (S (width h k))).
Local Abbreviation t h k := (VLParam (h+k)).
Local Abbreviation y h k := (outside h k).
Local Abbreviation inc := DeepPoint.add.
Local Abbreviation full h := (repeat true h).
Local Abbreviation p h := (GuardLimit.point h).

Definition box h k d r g := VLMax (VLMax r (gate h g)) (VLIMax (inc d (VLMax (peak h) (y h k))) (y h k)).
Definition lock h k := VLMax (inc (width h k) (peak h)) (t h k).
Definition seal h k := VLMax (lock h k) (strat_numeral (c h k)).
Definition layer h k := VLMax (strat_numeral (b h k)) (VLIMax (reference h) (t h k)).
Definition reduced h i := edit h (full h) i.

Lemma form h k d r g :
  vlevel_wf (width h k) r -> vlevel_wf (width h k) g -> vlevel_wf (width h k) (box h k d r g).
Proof.
  intros vr vg. pose proof (@outside_wf h k (width h k) ltac:(unfold width;lia)) as out_ok.
  split;split;try assumption;[exact (proj2 (proj2 (@SupportWeight.formed (width h k) h g
    ltac:(unfold width;lia) vg)))|apply DeepPoint.valid;split;[|exact out_ok];exact (proj1 (@SupportWeight.formed (width h k) h g ltac:(unfold width;lia) vg))].
Qed.

Lemma height h k d r g : d<=c h k -> depth r<=c h k -> depth g<=c h k -> depth (box h k d r g)<=c h k.
Proof.
  unfold box. cbn [depth]. rewrite DeepPoint.height,gates. cbn [depth]. rewrite peak0,outer0. lia.
Qed.

Lemma basic h k i :
  vlevel_wf (width h k) (reference h) /\ vlevel_wf (width h k) (reduced h i) /\
  vlevel_wf (width h k) (lock h k) /\ vlevel_wf (width h k) (seal h k) /\
  vlevel_wf (width h k) (layer h k).
Proof.
  destruct (MarkerWorld.formed_all h k (full h) i)
    as [[[[z a] _] r] [[[[e _] _] _] [[_ f] [[_ [_ wire_ok]] _]]]].
  assert (wt:vlevel_wf (width h k) (t h k)) by (cbn [vlevel_wf];unfold width;lia).
  assert (wl:vlevel_wf (width h k) (lock h k)).
  { split;[apply DeepPoint.valid|assumption].
    exact (proj1 (@SupportWeight.formed (width h k) h VLZero ltac:(unfold width;lia) I)). }
  split;[assumption|]. split;[exact f|]. split;[assumption|].
  split;split;try assumption;try apply WinnerHeight.numeral. now split.
Qed.

Lemma zero h k d r g : 0<h -> (forall x,val x r<=val x (reference h)) ->
  val [] (box h k d r g)=0.
Proof.
  intros pos le. specialize (le []).
  assert (off:val [] (peak h)=0).
  { apply Nat.le_antisymm;[apply peak_cap;intros;rewrite nth_overflow by (cbn;lia);lia|lia]. }
  assert (away:code h []<>full h).
  { intro all. pose proof (proj1 (GuardLimit.full h []) all 0 pos). exact (Nat.lt_irrefl _ H). }
  pose proof (proj2 (SupportWeight.signal h [] g) away).
  unfold reference in le. cbn [vlevel_eval] in le. rewrite off in le. cbn [vlevel_imax_nat] in le.
  unfold box. cbn [vlevel_eval]. rewrite (@MarkerRepair.short h k [] ltac:(cbn;lia)).
  cbn [vlevel_imax_nat]. lia.
Qed.

Lemma side_price h k d r g n : 0<h -> 0<k -> (forall x,val x r<=val x (reference h)) ->
  val (line h k 0 n) (box h k d r g)=S d.
Proof.
  intros pos ext le. set (x:=line h k 0 n).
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
  change (val x (box h k d r g)=S d).
  unfold box. cbn [vlevel_eval]. rewrite DeepPoint.raised.
  cbn [vlevel_eval]. rewrite once,none. cbn [vlevel_imax_nat]. lia.
Qed.

Lemma point_cheap h k d r g :
  (forall x,val x r<=val x (reference h)) -> val (p h) g<=b h k ->
  PeakCuts.hit h k (box h k d r g) (b h k).
Proof.
  intros le cap. exists (p h). split;[|apply GuardLimit.high].
  specialize (le (p h)). pose proof (proj1 (GuardDrop.repair h k)) as cheap.
  unfold GuardDrop.drop in cheap. cbn [vlevel_eval] in cheap.
  pose proof (WindowGuard.cap h (p h) g).
  pose proof (GuardDrop.covers h (p h)).
  unfold box. cbn [vlevel_eval].
  rewrite (@MarkerRepair.short h k (p h) ltac:(rewrite GuardLimit.point_eq,repeat_length;lia)).
  cbn [vlevel_imax_nat]. lia.
Qed.

Lemma close h k d r g : 0<h -> 0<k -> vlevel_wf (width h k) (box h k d r g) ->
  (forall x,val x r<=val x (reference h)) -> val (p h) g<=b h k ->
  (d=b h k \/ PeakCuts.hit h k (box h k d r g) (c h k)) -> total h k (box h k d r g).
Proof.
  intros pos ext wf le cap high.
  assert (free:route h k 0 (box h k d r g)).
  { apply constant. intro n. now rewrite !side_price by assumption. }
  apply (@FilterHit.classify h k _ wf).
  split;[now apply zero|]. split;[now apply point_cheap|]. split.
  - destruct high as [->|hit];[|assumption].
    apply (@FilterHit.route_hit h k _ _ 0 free). rewrite side_price by assumption. lia.
  - right;exists 0;split;[lia|exact free].
Qed.

Lemma capped h k : val (p h) (lock h k)<=b h k /\ val (p h) (layer h k)<=b h k.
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
