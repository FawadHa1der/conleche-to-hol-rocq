(** Every shallow decider must distinguish the maximum from each
    deleted axis and a gated version of the signal. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation solves h k := (DepthTotal.bounded h k 0).


Definition loud h k := peak (width h k).
Definition alone d i x := 0<nth i x 0 /\ val x (other d i)=0.
Definition needed h k x := 0<nth (h+k) x 0 /\ (0<k -> val x (other (h+k) h)=0).
Definition tag h k i x :=
  if i<?h+k then alone (width h k) i x else needed h k x.

Lemma unique d i x j : alone d i x -> j<d -> 0<nth j x 0 -> j=i.
Proof.
  intros [_ off] lt pos. destruct (Nat.eq_dec j i);[assumption|].
  pose proof (@included d i j x lt n). lia.
Qed.

Lemma apart h k : EscapePack.apart (width h k) (tag h k).
Proof.
  intros i j x lt le. unfold tag,width in *.
  destruct (Nat.ltb_spec i (h+k)),(Nat.ltb_spec j (h+k));intros a b.
  - exact (@unique _ j x i b lt (proj1 a)).
  - pose proof (@unique _ _ _ _ a (Nat.lt_succ_diag_r _) (proj1 b)). lia.
  - pose proof (@unique _ _ _ _ b (Nat.lt_succ_diag_r _) (proj1 a)). lia.
  - lia.
Qed.

Lemma peak_wf d n : d<=n -> vlevel_wf n (peak d).
Proof. intro lt. exact (proj1 (@SupportWeight.formed n d VLZero lt I)). Qed.

Lemma silent d : val [] (peak d)=0.
Proof. apply Nat.le_0_r,peak_cap. intros. rewrite nth_overflow by (cbn;lia). lia. Qed.

Lemma exclude d i x : (forall j,j<d -> j<>i -> nth j x 0=0) ->
  val x (other d i)=0.
Proof.
  induction d as [|d ih];intro all;[reflexivity|]. cbn [other].
  specialize (ih ltac:(intros;apply all;lia)).
  destruct (Nat.eqb_spec d i);[assumption|]. cbn [vlevel_eval].
  rewrite ih,all by lia. reflexivity.
Qed.

Lemma no h k n (a:machine n) : solves h k a -> run a (loud h k)<>true.
Proof.
  intro ok. unfold loud. pose proof (peak_wf (le_n (width h k))) as wf.
  rewrite (ok _ wf ltac:(rewrite peak0;lia)),(@DepthSmall.shallow h k _ wf ltac:(rewrite peak0;lia)).
  intros [_ [[i [lt off]]|[j [lt free]]]].
  - pose proof (@peak_lower (width h k) (axis i) i ltac:(unfold width;lia)).
    unfold axis in *. rewrite slot,Nat.eqb_refl in H. lia.
  - unfold route in free. cbv zeta in free.
    set (m:=val (line h k j 0) (peak (width h k))) in free.
    pose proof (@peak_lower (width h k) (line h k j (S m)) (h+k) ltac:(unfold width;lia)).
    rewrite endpt in H. lia.
Qed.

Lemma axis_needed h k n (a:machine n) i : solves h k a -> i<h+k ->
  exists x,In x (transcript a (loud h k)) /\ alone (width h k) i x.
Proof.
  intros ok lt. set (alt:=VLIMax (loud h k) (other (width h k) i)).
  assert (wf:vlevel_wf (width h k) alt) by
    (split;[apply peak_wf|apply WinnerPeak.scoped];lia).
  assert (yes:run a alt=true).
  { apply (ok _ wf).
    - unfold alt,loud. cbn [depth]. rewrite peak0,DepthFloor.other_zero;lia.
    - apply FilterHit.free_axis;[assumption|]. exists i. split;[assumption|].
      unfold alt. cbn [vlevel_eval]. rewrite exclude;[reflexivity|].
      intros j jl ne. unfold axis. rewrite slot,(proj2 (Nat.eqb_neq _ _) ne). reflexivity. }
  destruct (@HiddenCount.separate n a (loud h k) alt ltac:(pose proof (no ok);congruence))
    as [x [mem diff]]. exists x;split;[exact mem|].
  unfold alt,loud in diff. cbn [vlevel_eval] in diff. unfold vlevel_imax_nat in diff.
  destruct (@WinnerPeak.bounds (width h k) i x) as [bound [_ hit]].
  unfold alone. destruct (val x (other (width h k) i));[|lia]. split;[pose proof (hit ltac:(lia));lia|reflexivity].
Qed.
Print Assumptions apart.
Print Assumptions no.
Print Assumptions axis_needed.

Definition gate_side h k := if k=?0 then VLZero else other (h+k) h.
Definition alt h k := VLMax (peak (h+k)) (VLIMax (VLParam (h+k)) (gate_side h k)).
Lemma need h k n (a:machine n) : solves h k a ->
  exists x,In x (transcript a (loud h k)) /\ needed h k x.
Proof.
  intro ok.
  assert (wf:vlevel_wf (width h k) (alt h k)).
  { split;[apply peak_wf;unfold width;lia|].
    split;[unfold width;cbn;lia|]. unfold gate_side.
    destruct (k=?0);[exact I|apply WinnerPeak.scoped;unfold width;lia]. }
  assert (dep:depth (alt h k)<=0).
  { unfold alt,gate_side. cbn [depth]. rewrite peak0.
    destruct (k=?0);[reflexivity|rewrite DepthFloor.other_zero;lia]. }
  assert (zero:val [] (alt h k)=0).
  { unfold alt,gate_side. cbn [vlevel_eval]. rewrite silent.
    destruct (k=?0);[reflexivity|]. rewrite exclude;[reflexivity|].
    intros;rewrite nth_overflow by (cbn;lia);reflexivity. }
  assert (flat:forall t,val (line h k 0 t) (alt h k)=val (line h k 0 0) (peak (h+k))).
  { intro t. unfold alt. cbn [vlevel_eval].
    assert (off:val (line h k 0 t) (gate_side h k)=0).
    { unfold gate_side. destruct (Nat.eqb_spec k 0);[reflexivity|].
      apply exclude. intros i il ne. rewrite side by lia.
      destruct (Nat.eqb_spec i (h+0)),(Nat.eqb_spec i (h+k));lia. }
    rewrite off. unfold vlevel_imax_nat. rewrite Nat.max_0_r.
    apply (@SharedLevel.same_eval (h+k));[intros;apply SignalRoute.fixed;lia|apply peak_wf;lia]. }
  assert (yes:run a (alt h k)=true).
  { apply (ok _ wf dep),(@DepthSmall.shallow h k _ wf ltac:(lia)).
    split;[exact zero|]. right. exists 0. split;[lia|]. apply constant. intro. now rewrite !flat. }
  destruct (@HiddenCount.separate n a (loud h k) (alt h k) ltac:(pose proof (no ok);congruence))
    as [x [mem diff]]. exists x. split;[exact mem|].
  pose proof (proj1 (@WinnerPeak.bounds (h+k) h x)).
  unfold loud,alt,width in diff. cbn [peak vlevel_eval] in diff.
  unfold gate_side,vlevel_imax_nat in diff. unfold needed.
  destruct (Nat.eqb_spec k 0);[cbn in diff;lia|].
  destruct (val x (other (h+k) h));lia.
Qed.

Lemma cover h k n (a:machine n) : solves h k a ->
  EscapePack.covers (width h k) (tag h k) (transcript a (loud h k)).
Proof.
  intros ok i lt. unfold tag. destruct (Nat.ltb_spec i (h+k)).
  - now apply axis_needed.
  - now apply need.
Qed.

Theorem lower h k n (a:machine n) : solves h k a -> width h k<=n.
Proof.
  intro ok. rewrite <-(HiddenCount.size a (loud h k)).
  rewrite <-(@length_seq (width h k) 0) at 1.
  apply (@WinnerCount.pack _ _ (tag h k) _ (seq_NoDup _ _)).
  - intros i j x il jl. apply in_seq in il,jl. apply apart;lia.
  - intros i il. apply in_seq in il. apply (cover ok);lia.
Qed.

Print Assumptions need.
Print Assumptions cover.
Print Assumptions lower.
