(** An outside slot can witness a constant signal line costing exactly c.
    This leaves a separate low-cut question on the full marker support. *)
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

Fixpoint add (n:nat) u :=
  match n with 0=>u | S m=>VLSucc (add m u) end.

Lemma raised n u x : val x (add n u)=n+val x u.
Proof. induction n;[reflexivity|cbn [add vlevel_eval];now rewrite IHn]. Qed.

Lemma height n u : depth (add n u)=n+depth u.
Proof. induction n;[reflexivity|cbn [add depth];now rewrite IHn]. Qed.

Lemma valid d n u : vlevel_wf d u -> vlevel_wf d (add n u).
Proof. intro wf. induction n;assumption. Qed.

Definition open_price h k :=
  VLMax (VLMax (reference h) (gate h (VLParam (h+k))))
    (VLIMax (VLMax (add (low h k) (outside h k)) (RidgeGate.ridge h k)) (outside h k)).
Definition closed_price h k := VLMax (open_price h k) (RidgeGate.ridge h k).

Lemma scoped h k :
    vlevel_wf (width h k) (open_price h k) /\ vlevel_wf (width h k) (closed_price h k).
Proof.
  destruct (GuardDrop.scoped h k) as [[_ off] ref].
  pose proof (RidgeGate.scoped h k) as ridge.
  assert (ok:vlevel_wf (width h k) (open_price h k)).
  { split;split.
    - assumption.
    - exact (proj2 (proj2 (@formed (width h k) h (VLParam (h+k))
        ltac:(unfold width;lia) (Nat.lt_succ_diag_r _)))).
    - split;[now apply valid|assumption].
    - assumption. }
  exact (conj ok (conj ok ridge)).
Qed.

Lemma depths h k :
  depth (open_price h k)=low h k /\ depth (closed_price h k)=low h k.
Proof.
  unfold closed_price,open_price,RidgeGate.ridge. cbn [depth].
  rewrite !gates,RidgeGate.first_depth,price,height,outer0. cbn [depth]. unfold width. lia.
Qed.

Definition separates h k x :=
  code h x=repeat true h /\ val x (outside h k)=0 /\
    nth (h+k) x 0 < low h k+nth 0 x 0.

Lemma region h k x : val x (open_price h k)<>val x (closed_price h k) -> separates h k x.
Proof.
  unfold closed_price,open_price,RidgeGate.ridge,separates. cbn [vlevel_eval].
  pose proof (GuardDrop.covers h x).
  pose proof (WindowGuard.cap h x (RidgeGate.raise_first (low h k))) as bound.
  rewrite RidgeGate.first_eval in bound.
  destruct (list_eq_dec Bool.bool_dec (code h x) (repeat true h)) as [full|away].
  - pose proof (proj1 (proj1 (signal h x (VLParam (h+k))) full)) as wire.
    cbn [vlevel_eval] in wire. unfold vlevel_imax_nat. destruct (val x (outside h k));intuition lia.
  - pose proof (proj2 (signal h x (RidgeGate.raise_first (low h k))) away). intuition lia.
Qed.

Lemma obstructed h k : 0<h -> ~total h k (closed_price h k).
Proof.
  intros pos yes. apply (@FilterHit.classify h k _ (proj2 (scoped h k))) in yes
    as (_ & [x [le hi]] & _).
  unfold closed_price,open_price in le. cbn [vlevel_eval] in le. rewrite raised in le.
  assert (off:val x (outside h k)=0).
  { unfold vlevel_imax_nat in le. destruct (val x (outside h k));lia. }
  destruct (list_eq_dec Bool.bool_dec (code h x) (repeat true h)) as [full|away].
  - pose proof (proj1 (GuardLimit.full h x) full 0 pos).
    pose proof (proj1 (proj1 (signal h x (RidgeGate.raise_first (low h k))) full)) as ridge.
    rewrite RidgeGate.first_eval in ridge. unfold RidgeGate.ridge in le. lia.
  - rewrite (@PeakCuts.part h k x away) in hi. unfold GuardDrop.drop in hi.
    cbn [vlevel_eval] in hi. rewrite off in hi. cbn [vlevel_imax_nat] in hi. lia.
Qed.

Lemma quiet h k x : val x (outside h k)=0 -> val x (peak h)=0 ->
    code h x<>repeat true h -> val x (open_price h k)=0.
Proof.
  intros off none away. pose proof (proj2 (signal h x (VLParam (h+k))) away).
  unfold open_price,reference. cbn [vlevel_eval]. rewrite none,off. cbn [vlevel_imax_nat]. lia.
Qed.

Lemma zero h k : 0<h -> val [] (open_price h k)=0.
Proof.
  intro pos. apply quiet.
  - apply MarkerRepair.short. cbn. lia.
  - apply Nat.le_antisymm;[apply peak_cap;intros;rewrite nth_overflow by (cbn;lia);lia|lia].
  - intro full. pose proof (proj1 (GuardLimit.full h []) full 0 pos) as on.
    exact (Nat.lt_irrefl _ on).
Qed.

Lemma point h k : PeakCuts.hit h k (open_price h k) (low h k).
Proof.
  exists (GuardLimit.point h). split;[|apply GuardLimit.high].
  pose proof (proj1 (GuardDrop.repair h k)) as price.
  set (x:=GuardLimit.point h) in *.
  assert (off:val x (outside h k)=0)
    by (apply MarkerRepair.short;unfold x;now rewrite GuardLimit.point_eq,repeat_length).
  assert (last:nth (h+k) x 0=0)
    by (apply nth_overflow;unfold x;rewrite GuardLimit.point_eq,repeat_length;lia).
  pose proof (GuardDrop.covers h x).
  pose proof (WindowGuard.cap h x (VLParam (h+k))) as wire. cbn [vlevel_eval] in wire.
  unfold GuardDrop.drop in price. cbn [vlevel_eval] in price.
  unfold open_price. cbn [vlevel_eval]. rewrite off. cbn [vlevel_imax_nat]. lia.
Qed.

Lemma costly h k t : 0<h -> 0<k ->
  val (line h k 0 t) (open_price h k)=high h k.
Proof.
  intros pos ext. set (x:=line h k 0 t).
  assert (none:val x (peak h)=0).
  { apply Nat.le_antisymm;[apply peak_cap|lia]. intros i lt. unfold x.
    rewrite side by assumption. destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+k));lia. }
  assert (once:val x (outside h k)=1).
  { pose proof (@outer_lower h k x 0 ext) as lo.
    assert (here:nth (h+0) x 0=1) by (unfold x;rewrite side,Nat.eqb_refl by assumption;reflexivity).
    pose proof (@outside_le h k (h+k) x (le_n _)) as le.
    assert (small:val x (peak (h+k))<=1).
    { apply peak_cap. intros i lt. unfold x. rewrite side by assumption.
      destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+k));lia. }
    lia. }
  assert (away:code h x<>repeat true h).
  { intro full. pose proof (proj1 (GuardLimit.full h x) full 0 pos).
    pose proof (@peak_lower h x 0 pos). lia. }
  pose proof (proj2 (signal h x (VLParam (h+k))) away).
  pose proof (proj2 (signal h x (RidgeGate.raise_first (low h k))) away).
  unfold open_price,reference,RidgeGate.ridge. cbn [vlevel_eval]. rewrite raised,none,once.
  cbn [vlevel_imax_nat]. lia.
Qed.

Lemma total_open h k : 0<h -> 0<k -> total h k (open_price h k).
Proof.
  intros pos ext. apply (@FilterHit.classify h k _ (proj1 (scoped h k))).
  assert (ok:route h k 0 (open_price h k)).
  { apply constant. intro t. now rewrite !costly by assumption. }
  split;[now apply zero|]. split;[apply point|]. split.
  - apply (@FilterHit.route_hit h k _ _ 0 ok). rewrite costly by assumption. lia.
  - right. exists 0. split;[lia|exact ok].
Qed.

Theorem demand h k D qs read : 0<h -> 0<k -> width h k<D -> FlatList.works h k D qs read ->
  exists x,In x qs /\ separates h k x.
Proof.
  intros pos ext deep ok.
  destruct (scoped h k) as [wf wg]. destruct (depths h k) as [dh dk].
  assert (diff:run (ask qs read) (open_price h k)<>run (ask qs read) (closed_price h k)).
  { rewrite (proj1 (plays _ _ _)),(proj1 (plays _ _ _)). intro eq.
    apply (@obstructed h k pos). apply (ok _ wg ltac:(lia)).
    rewrite <-eq. apply (ok _ wf ltac:(lia)). now apply total_open. }
  destruct (@HiddenCount.separate _ _ _ _ diff) as (x & mem & sep).
  rewrite (proj2 (plays _ _ _)) in mem. exists x. split;[assumption|now apply region].
Qed.

Print Assumptions raised.
Print Assumptions height.
Print Assumptions valid.
Print Assumptions scoped.
Print Assumptions depths.
Print Assumptions region.
Print Assumptions obstructed.
Print Assumptions quiet.
Print Assumptions zero.
Print Assumptions point.
Print Assumptions costly.
Print Assumptions total_open.
Print Assumptions demand.
