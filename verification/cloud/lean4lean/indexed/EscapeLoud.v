(** The input with unconditional signal requires all ordinary axes
    with the signal off. A further probe has the signal on and can
    involve at most the first outside coordinate. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
From Joint Require GuardDrop GuardSignal GuardLimit GuardRay.

From Joint Require Import SignalRoute SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require SignalRouteTest SignalRouteFast.

From Joint Require Import SignalRouteLower EscapeLock.

From Joint Require Import EscapePrice.

From Joint Require Import EscapeRow.

From Joint Require Import EscapePack.


Definition probe h k xs :=
  0<nth (h+k) xs 0 /\ val xs (other (h+k) h)=0.

Lemma loud_probe h k n (a:machine n) p :
  0<h -> 0<k -> solves h k a ->
  exists xs, In xs (transcript a (loud h k p)) /\ probe h k xs.
Proof.
  intros pos side_pos ok. pose proof (@loud_no h k n a p pos ok) as no.
  set (alt:=VLMax (toll h k p) (VLIMax (VLParam (h+k)) (other (h+k) h))).
  assert (sc:vlevel_wf (width h k) alt).
  { split;[exact (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (toll_wf h k p))|].
    split;[unfold width;cbn;lia|apply WinnerPeak.scoped;unfold width;lia]. }
  assert (orig:val [] alt=0).
  { unfold alt. cbn [vlevel_eval].
    rewrite (@toll_zero h k p [] pos (@origin_empty _)),exclude;[reflexivity|].
    intros;rewrite nth_overflow by (cbn;lia);reflexivity. }
  assert (flat:forall t,val (line h k 0 t) alt=val (line h k 0 0) (toll h k p)).
  { intro t. unfold alt. cbn [vlevel_eval].
    rewrite exclude.
    - unfold vlevel_imax_nat.
      rewrite Nat.max_0_r. apply (@SharedLevel.same_eval (h+k));[|apply toll_wf].
      intros;apply SignalRoute.fixed;lia.
    - intros j lt ne. rewrite side by assumption.
      destruct (Nat.eqb_spec j (h+0)),(Nat.eqb_spec j (h+k));lia. }
  assert (yes:run a alt=true).
  { apply (ok _ sc orig),(@SignalRoute.exact h k _ sc orig). right. exists 0. split;[lia|].
    apply constant. intro t. now rewrite !flat. }
  destruct (@HiddenCount.separate n a (loud h k p) alt ltac:(congruence)) as [xs [mem diff]].
  exists xs. split;[assumption|]. unfold probe.
  pose proof (proj1 (WinnerPeak.bounds (h+k) h xs)).
  pose proof (toll_peak h k p xs). unfold alt,loud in diff.
  cbn [vlevel_eval] in diff. unfold vlevel_imax_nat in diff.
  destruct (val xs (other (h+k) h));lia.
Qed.

Definition loud_tag h k i xs :=
  if i <? h+k then single (S (h+k)) i xs else probe h k xs.

Lemma loud_apart h k : apart (S (h+k)) (loud_tag h k).
Proof.
  intros i j xs il jl. unfold loud_tag.
  destruct (Nat.ltb_spec i (h+k)),(Nat.ltb_spec j (h+k));intros a b.
  - exact (@one _ j xs i b ltac:(lia) (proj1 a)).
  - pose proof (@one _ i xs (h+k) a ltac:(lia) (proj1 b)). lia.
  - pose proof (@one _ j xs (h+k) b ltac:(lia) (proj1 a)). lia.
  - lia.
Qed.

Lemma loud_spare h k xs i : i<h -> 0<nth i xs 0 ->
  ~single (S (h+k)) i xs -> spare (S (h+k)) (loud_tag h k) xs.
Proof.
  intros lt pos ne j jl. unfold loud_tag. destruct (Nat.ltb_spec j (h+k));intro hit.
  - pose proof (@one _ j xs i hit ltac:(lia) pos). congruence.
  - pose proof (@included (h+k) h i xs ltac:(lia) ltac:(lia)). destruct hit. lia.
Qed.

Lemma shrink d i xs : single (S d) i xs -> single d i xs.
Proof.
  intros [on off]. split;[assumption|]. cbn [other] in off.
  destruct (d=?i);cbn [vlevel_eval] in off;lia.
Qed.

Theorem loud_cost h k n (a:machine n) p x y i :
  0<k -> solves h k a -> i<h ->
  In x (transcript a (loud h k p)) -> In y (transcript a (loud h k p)) ->
  0<nth i x 0 -> ~single (h+k) i x ->
  single (h+k) i y -> 0<nth (h+k) y 0 -> h+k+3<=n.
Proof.
  intros side_pos ok lt mx my on many sy yes.
  replace (h+k+3) with (S (h+k)+2) by lia.
  rewrite <-(HiddenCount.size a (loud h k p)).
  apply (@two _ _ _ x y (@loud_apart h k));try assumption.
  - intros j jl. unfold loud_tag. destruct (Nat.ltb_spec j (h+k)).
    + now apply (@loud_axis h k n a p j ltac:(lia)).
    + now apply (@loud_probe h k n a p ltac:(lia)).
  - congruence.
  - apply (@loud_spare h k x i lt on). intro sx. now apply many,shrink.
  - apply (@loud_spare h k y i lt (proj1 sy)). intro s.
    pose proof (@one _ _ _ _ s (Nat.lt_succ_diag_r _) yes). lia.
Qed.

Print Assumptions loud_probe.
Print Assumptions loud_apart.
Print Assumptions loud_spare.
Print Assumptions loud_cost.
