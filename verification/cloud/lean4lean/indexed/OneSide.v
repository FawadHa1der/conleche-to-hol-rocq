(** With a single outside slot both a low signal winner and a
    separate delayed signal probe are forced on the same support. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratClosed SharedLevel SupportWeight WinnerErase WinnerFocus
  WindowCount WindowGuard WindowWorld MarkerWorld PeakCuts SignalRoute FlatList.
From Joint Require GuardDrop GuardSignal GuardLimit FilterHit PeakMachine DeepPoint DeepLower.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation W h := (width h 1).
Local Abbreviation B h := (S (W h)).
Local Abbreviation C h := (S (B h)).
Local Abbreviation Y h := (VLParam h).
Local Abbreviation T h := (VLParam (h+1)).
Local Abbreviation plus2 u := (VLSucc (VLSucc u)).
Local Abbreviation floor h := (DeepPoint.add (C h) VLZero).
Local Abbreviation total h := (PeakMachine.total h 1).

Definition pulse h x :=
  val x (peak h)=0 /\ 0<nth h x 0 /\ nth h x 0<=nth (h+1) x 0.

Definition light h :=
  VLMax (VLIMax (floor h) (peak h))
    (VLIMax (VLMax (VLMax (plus2 (Y h)) (plus2 (T h)))
                    (VLIMax (DeepPoint.add (W h) (Y h)) (T h))) (Y h)).
Definition heavy h :=
  VLMax (light h) (VLIMax (VLIMax (floor h) (T h)) (Y h)).
Definition loose h :=
  VLMax (VLIMax (T h) (peak h))
        (VLIMax (DeepPoint.add (B h) (Y h)) (Y h)).
Definition tight h := VLMax (loose h) (VLIMax (T h) (Y h)).

Lemma forms h : vlevel_wf (W h) (light h) /\ vlevel_wf (W h) (heavy h) /\
    vlevel_wf (W h) (loose h) /\ vlevel_wf (W h) (tight h).
Proof.
  assert (base:vlevel_wf (W h) (peak h))
    by exact (proj1 (@formed (W h) h VLZero ltac:(unfold width;lia) I)).
  assert (floor_ok:vlevel_wf (W h) (floor h)) by (apply DeepPoint.valid;exact I).
  assert (a:vlevel_wf (W h) (Y h)) by (change (h<W h);unfold width;lia).
  assert (b:vlevel_wf (W h) (T h)) by exact (Nat.lt_succ_diag_r _).
  assert (lo:vlevel_wf (W h) (light h)).
  { split;[now split|]. split;[split;[now split|split;[apply DeepPoint.valid|]]|];assumption. }
  assert (hi:vlevel_wf (W h) (loose h)).
  { split;[now split|]. split;[apply DeepPoint.valid|];assumption. }
  split;[assumption|]. split;[split;[assumption|split;[now split|assumption]]|].
  split;[assumption|split;[assumption|now split]].
Qed.

Lemma depths h : depth (light h)<=C h /\ depth (heavy h)<=C h /\
    depth (loose h)<=C h /\ depth (tight h)<=C h.
Proof.
  unfold heavy,tight,light,loose. cbn [depth].
  rewrite !DeepPoint.height,peak0. cbn [depth]. lia.
Qed.

Lemma empty h : val [] (peak h)=0.
Proof.
  apply Nat.le_antisymm;[apply peak_cap|lia].
  intros;rewrite nth_overflow by (cbn;lia);lia.
Qed.

Lemma marker h t : 0<h -> val (line h 1 1 t) (peak h)=1 /\
  nth h (line h 1 1 t) 0=0 /\ nth (h+1) (line h 1 1 t) 0=t.
Proof.
  intro pos. rewrite endpt,SignalRoute.last.
  assert (on:forall i,i<h -> nth i (GuardSignal.ray h 1 t) 0=1).
  { intros i lt. rewrite GuardSignal.blocks,(proj2 (Nat.ltb_lt _ _) lt). reflexivity. }
  split.
  - apply Nat.le_antisymm;[apply peak_cap;intros;now rewrite on|].
    rewrite <-(on 0 pos) at 1. exact (@peak_lower h _ 0 pos).
  - rewrite GuardSignal.blocks,Nat.ltb_irrefl,(proj2 (Nat.eqb_neq h (h+1)) ltac:(lia));auto.
Qed.

Lemma outside h t : val (line h 1 0 t) (peak h)=0 /\
  nth h (line h 1 0 t) 0=1 /\ nth (h+1) (line h 1 0 t) 0=t.
Proof.
  rewrite endpt. split.
  - apply Nat.le_antisymm;[apply peak_cap|lia]. intros i lt.
    rewrite side by lia. destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+1));lia.
  - rewrite side by lia. now rewrite Nat.add_0_r,Nat.eqb_refl.
Qed.

Lemma first h r : val r (light h)<>val r (heavy h) ->
  pulse h r /\ nth (h+1) r 0<=h+1.
Proof.
  unfold pulse,heavy,light. cbn [vlevel_eval]. rewrite !DeepPoint.raised.
  cbn [vlevel_eval]. unfold width,vlevel_imax_nat.
  destruct (nth h r 0),(nth (h+1) r 0),(val r (peak h));lia.
Qed.

Lemma last h r : val r (loose h)<>val r (tight h) ->
  pulse h r /\ B h+nth h r 0<nth (h+1) r 0.
Proof.
  unfold pulse,tight,loose. cbn [vlevel_eval]. rewrite !DeepPoint.raised.
  cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth h r 0),(val r (peak h));lia.
Qed.

Lemma weight_off h : weight (repeat false h)=0.
Proof. induction h;[reflexivity|cbn;assumption]. Qed.

Lemma price h r : 0<h -> val r (peak h)=0 ->
  val r (out h 1) =
  Nat.max (B h)
    (if 0<?nth h r 0 then
       if 0<?nth (h+1) r 0 then 3+Nat.max (nth h r 0) (nth (h+1) r 0)
       else 2+nth h r 0
     else 0).
Proof.
  intros pos none.
  assert (away:code h r<>repeat true h).
  { intro full. pose proof (proj1 (GuardLimit.full h r) full 0 pos).
    pose proof (@peak_lower h r 0 pos). lia. }
  rewrite (@PeakCuts.part h 1 r away).
  assert (p:val r (reference h)=0) by (unfold reference;cbn [vlevel_eval];now rewrite none).
  assert (y:val r (WindowGuard.outside h 1)=nth h r 0).
  { change (Nat.max 0 (nth (h+0) r 0)=nth h r 0). rewrite Nat.add_0_r. reflexivity. }
  unfold GuardDrop.drop. cbn [vlevel_eval]. rewrite p,y.
  assert (z:val r (peak (W h))=Nat.max (nth h r 0) (nth (h+1) r 0)).
  { change (Nat.max (val r (peak (h+1))) (nth (h+1) r 0)=Nat.max (nth h r 0) (nth (h+1) r 0)).
    replace (peak (h+1)) with (peak (S h)) by now rewrite Nat.add_1_r.
    cbn [peak vlevel_eval]. rewrite none. reflexivity. }
  assert (w:weight (code (W h) r)=
      (if 0<?nth (h+1) r 0 then 1 else 0)+(if 0<?nth h r 0 then 1 else 0)).
  { change (weight ((0<?nth (h+1) r 0)::code (h+1) r)=(if 0<?nth (h+1) r 0 then 1 else 0)+(if 0<?nth h r 0 then 1 else 0)).
    replace (code (h+1) r) with (code (S h) r) by now rewrite Nat.add_1_r.
    cbn [code weight]. rewrite (@WindowGuard.off h r none),weight_off.
    destruct (0<?nth (h+1) r 0),(0<?nth h r 0);reflexivity. }
  destruct (Nat.eq_dec (nth h r 0) 0) as [eq|ne];[now rewrite eq|].
  rewrite (@payment (W h) r ltac:(lia)),z,w. unfold vlevel_imax_nat.
  destruct (nth h r 0),(nth (h+1) r 0);cbn [Nat.ltb Nat.leb];lia.
Qed.

Lemma heavy_no h : 0<h -> ~total h (heavy h).
Proof.
  intros pos ok. apply (@FilterHit.classify h 1 _ (proj1 (proj2 (forms h)))) in ok as
    (_ & [r [le gt]] & _).
  unfold heavy,light in le. cbn [vlevel_eval] in le. rewrite !DeepPoint.raised in le.
  cbn [vlevel_eval] in le. unfold vlevel_imax_nat in le.
  assert (none:val r (peak h)=0) by (destruct (val r (peak h));lia).
  rewrite (@price h r pos none) in gt.
  destruct (nth h r 0),(nth (h+1) r 0);cbn [Nat.ltb Nat.leb] in *;lia.
Qed.

Lemma light_yes h : 0<h -> total h (light h).
Proof.
  intro pos. apply (@FilterHit.classify h 1 _ (proj1 (forms h))).
  assert (on:forall t,val (line h 1 1 t) (light h)=C h).
  { intro t. destruct (marker t pos) as [one [zero _]].
    unfold light. cbn [vlevel_eval]. rewrite !DeepPoint.raised.
    cbn [vlevel_eval]. rewrite one,zero. cbn [vlevel_imax_nat]. lia. }
  assert (free:route h 1 1 (light h)) by (apply constant;intro t;now rewrite !on).
  split.
  - unfold light. cbn [vlevel_eval]. now rewrite empty,!nth_overflow by (cbn;lia).
  - split.
    + exists (line h 1 0 (h+1)).
      destruct (outside h (h+1)) as [none [one signal]].
      split.
      * unfold light. cbn [vlevel_eval]. rewrite !DeepPoint.raised. cbn [vlevel_eval].
        rewrite none,one,signal. unfold vlevel_imax_nat,width.
        destruct (h+1) eqn:e;lia.
      * rewrite (@price h _ pos none),one,signal,(proj2 (Nat.ltb_lt 0 (h+1)) ltac:(lia)).
        change (B h<Nat.max (B h) (3+Nat.max 1 (h+1))). unfold width;lia.
    + split.
      * apply (@FilterHit.route_hit h 1 _ _ 1 free). rewrite on. lia.
      * right. exists 1. auto.
Qed.

Lemma loose_yes h : 0<h -> total h (loose h).
Proof.
  intro pos. apply (@FilterHit.classify h 1 _ (proj1 (proj2 (proj2 (forms h))))).
  assert (on:forall t,val (line h 1 0 t) (loose h)=C h).
  { intro t. destruct (outside h t) as [none [one _]].
    unfold loose. cbn [vlevel_eval]. rewrite DeepPoint.raised. cbn [vlevel_eval].
    rewrite none,one. cbn [vlevel_imax_nat]. lia. }
  assert (free:route h 1 0 (loose h)) by (apply constant;intro t;now rewrite !on).
  split.
  - unfold loose. cbn [vlevel_eval]. now rewrite empty,!nth_overflow by (cbn;lia).
  - split.
    + exists (line h 1 1 0). destruct (marker 0 pos) as [one [zero last0]].
      split.
      * unfold loose. cbn [vlevel_eval]. rewrite one,zero,last0. cbn [vlevel_imax_nat]. lia.
      * rewrite top_base. apply GuardLimit.high.
    + split.
      * apply (@FilterHit.route_hit h 1 _ _ 0 free). rewrite on. lia.
      * right. exists 0. auto.
Qed.

Lemma tight_no h : 0<h -> ~total h (tight h).
Proof.
  intros pos yes. apply (@FilterHit.classify h 1 _ (proj2 (proj2 (proj2 (forms h))))) in yes
    as (_ & _ & _ & [[i [lt zero]]|[j [le free]]]).
  - assert (one:nth i (axis i) 0=1) by (unfold axis;now rewrite slot,Nat.eqb_refl).
    unfold tight,loose in zero. cbn [vlevel_eval] in zero. unfold vlevel_imax_nat in zero.
    destruct (lt_dec i h) as [il|ge].
    + pose proof (@peak_lower h (axis i) i il).
      destruct (val (axis i) (peak h));lia.
    + replace i with h in * by lia. rewrite one in zero. lia.
  - unfold route in free. set (n:=val (line h 1 j 0) (tight h)) in free.
    destruct j as [|[|j]];[| |lia].
    + destruct (outside h (S n)) as [none [one signal]].
      unfold tight in free. cbn [vlevel_eval] in free.
      rewrite one,signal in free. cbn [vlevel_imax_nat] in free. lia.
    + destruct (marker (S n) pos) as [one [none signal]].
      unfold tight,loose in free. cbn [vlevel_eval] in free.
      rewrite one,signal in free. cbn [vlevel_imax_nat] in free. lia.
Qed.

Theorem pair h D qs read : 0<h -> C h<=D -> works h 1 D qs read ->
  exists x y,In x qs /\ In y qs /\ x<>y /\ pulse h x /\ pulse h y.
Proof.
  intros pos deep ok. destruct (forms h) as (a & b & c & d).
  destruct (depths h) as (ad & bd & cd & dd).
  destruct (@DeepLower.distinguish h 1 D qs read _ _ ok a b ltac:(lia) ltac:(lia)
    (light_yes pos) (heavy_no pos)) as (x & mx & dx).
  destruct (@DeepLower.distinguish h 1 D qs read _ _ ok c d ltac:(lia) ltac:(lia)
    (loose_yes pos) (tight_no pos)) as (y & my & dy).
  apply first in dx as [px lo]. apply last in dy as [py hi].
  exists x,y. split;[assumption|]. split;[assumption|]. split;[|auto].
  intro eq. subst y. unfold width in hi. lia.
Qed.

Print Assumptions forms.
Print Assumptions depths.
Print Assumptions empty.
Print Assumptions marker.
Print Assumptions outside.
Print Assumptions first.
Print Assumptions last.
Print Assumptions weight_off.
Print Assumptions price.
Print Assumptions heavy_no.
Print Assumptions light_yes.
Print Assumptions loose_yes.
Print Assumptions tight_no.
Print Assumptions pair.
