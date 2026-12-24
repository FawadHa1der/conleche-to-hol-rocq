(** Separate prices for each marker and for their conjunction.
    Prices are silent off support. The toll ignores the signal. *)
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


Fixpoint fees (h:nat) (p:nat->nat) :=
  match h with
  | 0=>VLZero
  | S i=>VLMax (fees i p) (VLIMax (strat_numeral (p i)) (VLParam i))
  end.

Definition toll h k p :=
  VLMax (peak (h+k)) (VLMax (fees h p) (gate h (strat_numeral (p h)))).
Definition quiet h k p := VLMax (toll h k p) (base h k 0).
Definition loud h k p := VLMax (toll h k p) (VLParam (h+k)).
Definition fire h k j xs :=
  if j=?h then live h k xs k else 0 <? nth j xs 0.

Lemma fees_wf h p U : h<=U -> vlevel_wf U (fees h p).
Proof.
  induction h as [|h ih];intro le;[exact I|]. split;[apply ih;lia|].
  split;[exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _))|cbn;lia].
Qed.

Lemma toll_wf h k p : vlevel_wf (h+k) (toll h k p).
Proof.
  split;[exact (proj1 (@SupportWeight.formed (h+k) (h+k) VLZero (le_n _) I))|].
  split;[apply fees_wf;lia|].
  exact (proj2 (proj2 (@SupportWeight.formed (h+k) h _ ltac:(lia)
    (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf (p h)))))).
Qed.

Lemma toll_peak h k p xs : val xs (peak (h+k))<=val xs (toll h k p).
Proof. apply Nat.le_max_l. Qed.

Lemma fees_empty h p : val [] (fees h p)=0.
Proof.
  induction h as [|h ih];[reflexivity|]. cbn [fees vlevel_eval].
  rewrite ih,nth_overflow by (cbn;lia). reflexivity.
Qed.

Lemma toll_zero h k p xs : 0<h ->
  (forall j,j<h+k -> nth j xs 0=0) -> val xs (toll h k p)=0.
Proof.
  intros pos emp.
  assert (e : val xs (toll h k p)=val [] (toll h k p)).
  { apply (@SharedLevel.same_eval (h+k));[|apply toll_wf].
    intros. rewrite emp by assumption. rewrite nth_overflow by (cbn;lia). reflexivity. }
  rewrite e. unfold toll. cbn [vlevel_eval]. rewrite fees_empty.
  assert (small:forall d,val [] (peak d)<=0).
  { intro. apply peak_cap. intros;rewrite nth_overflow by (cbn;lia);lia. }
  destruct (SupportWeight.signal h [] (strat_numeral (p h))) as [on off].
  assert (none : code h []<>repeat true h).
  { intro full. specialize (on full). specialize (small h). specialize (proj2 on pos). lia. }
  specialize (off none). pose proof (small h). pose proof (small (h+k)). lia.
Qed.

Lemma fee_cap h p i xs : i<h -> 0<nth i xs 0 -> p i<=val xs (fees h p).
Proof.
  induction h as [|h ih];intros lt on;[lia|]. cbn [fees vlevel_eval].
  destruct (Nat.eq_dec i h) as [->|ne].
  - rewrite strat_numeral_eval. unfold vlevel_imax_nat. destruct (nth h xs 0);lia.
  - specialize (ih ltac:(lia) on). lia.
Qed.

Lemma covered h k p xs j : j<=h -> fire h k j xs=true -> p j<=val xs (toll h k p).
Proof.
  unfold fire,toll. cbn [vlevel_eval]. destruct (Nat.eqb_spec j h) as [->|ne];intros le on.
  - apply opened in on. pose proof (proj1 (proj1 (SupportWeight.signal _ _ (strat_numeral (p h))) on)).
    rewrite strat_numeral_eval in H. lia.
  - apply Nat.ltb_lt in on. pose proof (@fee_cap h p j xs ltac:(lia) on). lia.
Qed.

Lemma fees_same h p q xs :
  (forall j,j<h -> 0<nth j xs 0 -> p j=q j) -> val xs (fees h p)=val xs (fees h q).
Proof.
  induction h as [|h ih];intro same;[reflexivity|]. cbn [fees vlevel_eval].
  rewrite ih by (intros;apply same;lia).
  destruct (nth h xs 0) eqn:e;[reflexivity|]. rewrite same by lia. reflexivity.
Qed.

Lemma local_price h k p q xs :
  (forall j, fire h k j xs=true -> p j=q j) ->
  val xs (quiet h k p)=val xs (quiet h k q).
Proof.
  intro same. unfold quiet,toll. cbn [vlevel_eval].
  rewrite (@fees_same h p q xs).
  - destruct (live h k xs k) eqn:e.
    + rewrite (same h) by (unfold fire;now rewrite Nat.eqb_refl). reflexivity.
    + rewrite (@WindowGuard.closed h xs (strat_numeral (p h)) (strat_numeral (q h)));
        [reflexivity|intro bad;apply (@opened h k xs) in bad;congruence].
  - intros j lt on. apply same. unfold fire. destruct (Nat.eqb_spec j h);[lia|now apply Nat.ltb_lt].
Qed.

Lemma amount h k p xs : val xs (quiet h k p)=
  if active h k xs then val xs (loud h k p) else val xs (toll h k p).
Proof.
  pose proof (toll_peak h k p xs). unfold quiet,loud. cbn [vlevel_eval].
  rewrite paid. destruct (active h k xs);lia.
Qed.

Print Assumptions toll_wf.
Print Assumptions toll_zero.
Print Assumptions covered.
Print Assumptions local_price.
Print Assumptions amount.
