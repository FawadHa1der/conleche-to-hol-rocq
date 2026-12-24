(** A family of delayed signal activations. The price C is revealed
    only on a live route, and every signal edit is invisible up to C. *)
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

From Joint Require Import SignalRoute.

Section Board.
Variable h k:nat.

Definition live xs j :=
  if j=?k then forallb (fun b=>b) (code h xs) else 0 <? nth (h+j) xs 0.
Definition cell j z := if j=?k then gate h z else VLIMax z (VLParam (h+j)).
Fixpoint table js z :=
  match js with
  | []=>peak (h+k)
  | j::rs=>VLMax (cell j z) (table rs z)
  end.
Definition ids:=seq 0 (S k).
Definition valid js := forall j,In j js -> j<=k.
Definition clear i:=remove Nat.eq_dec i ids.

Lemma all_ids j : In j ids <-> j<=k.
Proof. unfold ids. rewrite in_seq. lia. Qed.
Lemma rest i j : In j (clear i) <-> j<=k /\ j<>i.
Proof. unfold clear. rewrite <-all_ids. split;[apply in_remove|intros [hit ne];now apply in_in_remove]. Qed.
Lemma ok : valid ids.
Proof. intros i. apply all_ids. Qed.
Lemma ok_rest i : valid (clear i).
Proof. intros j. rewrite rest. tauto. Qed.

Lemma wf js z : valid js -> vlevel_wf (width h k) z ->
  vlevel_wf (width h k) (table js z).
Proof.
  intros good level. unfold width in *. induction js as [|j rs ih].
  - exact (proj1 (@SupportWeight.formed _ (h+k) z (Nat.le_succ_diag_r _) level)).
  - split;[|apply ih;intros i hit;apply good;now right].
    pose proof (good j (or_introl eq_refl)).
    unfold cell. destruct (j=?k).
    + exact (proj2 (proj2 (@SupportWeight.formed (S (h+k)) h z ltac:(lia) level))).
    + split;[assumption|cbn;lia].
Qed.

Lemma opened xs : live xs k=true <-> code h xs=repeat true h.
Proof.
  unfold live. rewrite Nat.eqb_refl. rewrite <-(code_length h xs) at 3.
  generalize (code h xs). intro w. induction w as [|[|] w ih];[now split| |].
  - cbn. rewrite ih. split;congruence.
  - split;discriminate.
Qed.

Lemma eval js z xs : valid js ->
  val xs (table js z)=Nat.max (val xs (peak (h+k)))
    (if existsb (live xs) js then val xs z else 0).
Proof.
  induction js as [|j rs ih];intro good;[cbn;lia|].
  pose proof (good j (or_introl eq_refl)) as lt.
  cbn [table vlevel_eval existsb]. rewrite ih by (intros i hit;apply good;now right).
  unfold cell. destruct (Nat.eqb_spec j k) as [->|ne].
  - pose proof (@peak_le h (h+k) xs ltac:(lia)).
    pose proof (WindowGuard.cap h xs z).
    destruct (live xs k) eqn:e;cbn [orb].
    + apply opened in e. pose proof (proj1 (proj1 (SupportWeight.signal h xs z) e)). destruct (existsb (live xs) rs);lia.
    + assert (miss : code h xs<>repeat true h) by (intro a;apply opened in a;congruence).
      pose proof (proj2 (SupportWeight.signal h xs z) miss). lia.
  - assert (e : live xs j=(0 <? nth (h+j) xs 0)).
    { unfold live. now rewrite (proj2 (Nat.eqb_neq _ _) ne). }
    rewrite e. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    pose proof (@peak_lower (h+k) xs (h+j) ltac:(lia)).
    destruct (nth (h+j) xs 0),(existsb (live xs) rs);cbn [Nat.ltb Nat.leb orb];lia.
Qed.

Definition input C js:=VLMax (table ids (strat_numeral C)) (table js (VLParam (h+k))).
Definition base C:=input C ids.
Definition erase C i:=input C (clear i).
Definition mute C i:=VLIMax (base C) (other (h+k) i).

Lemma scoped C js : valid js -> vlevel_wf (width h k) (input C js).
Proof.
  intro good. split;apply wf;[exact ok| |exact good|].
  - exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf C)).
  - unfold width. cbn. lia.
Qed.

Lemma price C js xs : valid js ->
  val xs (input C js)=Nat.max (Nat.max (val xs (peak (h+k)))
    (if existsb (live xs) ids then C else 0))
    (if existsb (live xs) js then nth (h+k) xs 0 else 0).
Proof.
  intro good. unfold input. cbn [vlevel_eval]. rewrite !eval by (assumption || exact ok).
  rewrite strat_numeral_eval. cbn [vlevel_eval]. lia.
Qed.
End Board.

Print Assumptions all_ids.
Print Assumptions rest.
Print Assumptions ok.
Print Assumptions ok_rest.
Print Assumptions wf.
Print Assumptions opened.
Print Assumptions eval.
Print Assumptions scoped.
Print Assumptions price.
