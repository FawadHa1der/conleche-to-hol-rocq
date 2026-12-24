(** Make the constant floor another potential winner by instantiating
    a permanently positive slot. This lets every support carry one
    more independent piece of information, including the empty one. *)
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

Definition substitution d := map VLParam (seq 0 d) ++ [strat_numeral 2].
Definition fixed d := vlevel_inst (substitution d) (reference (S d)).
Definition drop d w i := vlevel_inst (substitution d) (edit (S d) w i).

Lemma wf d e : vlevel_wf d (vlevel_inst (substitution d) e).
Proof.
  apply vlevel_inst_wf_any. unfold substitution. apply Forall_app. split.
  - apply Forall_forall. intros x m. apply in_map_iff in m as [i [<- hit]].
    apply in_seq in hit. cbn [vlevel_wf]. lia.
  - constructor;[exact (vlevel_wf_mono _ (Nat.le_0_l d) (strat_numeral_wf 2))|constructor].
Qed.

Lemma evaluates xs d : length xs = d ->
  map (val xs) (substitution d) = xs ++ [2].
Proof.
  intro size. unfold substitution. rewrite map_app,map_map. f_equal.
  apply nth_ext with (d:=0) (d':=0);[now rewrite length_map,length_seq|].
  intros n lt. rewrite length_map,length_seq in lt.
  assert (inside : n < length (map (fun i => val xs (VLParam i)) (seq 0 d))) by now rewrite length_map,length_seq.
  rewrite (nth_indep _ 0 ((fun i => val xs (VLParam i)) 0) inside).
  rewrite (map_nth (fun i => val xs (VLParam i)) (seq 0 d) 0 n),seq_nth by lia. reflexivity.
Qed.

Lemma reveal d xs w i : val xs (drop d w i) <> val xs (fixed d) <->
  let ys := map (val xs) (substitution d) in
  code (S d) ys = w /\ val ys (other (S d) i) < val ys (peak (S d)).
Proof. unfold drop,fixed. rewrite !vlevel_inst_eval. apply changed_iff. Qed.

Lemma focus_constant w :
  exists xs, val xs (drop (length w) (true::w) (length w)) <> val xs (fixed (length w)).
Proof.
  set (xs := SupportLadder.slots w 1). exists xs.
  destruct (SupportLadder.assignment w (le_n _) [2]) as [mask [le _]].
  fold xs in mask,le. rewrite reveal, evaluates by apply SupportLadder.width_slots.
  cbn [code other peak vlevel_eval]. rewrite Nat.eqb_refl,mask.
  assert (top : nth (length w) (xs ++ [2]) 0 = 2).
  { rewrite <- (SupportLadder.width_slots w 1). apply nth_middle. }
  rewrite top. split;[reflexivity|]. pose proof (proj1 (bounds (length w) (length w) (xs ++ [2]))). lia.
Qed.

Lemma focus_slot w i : In i (positions w) ->
  exists xs, val xs (drop (length w) (true::w) i) <> val xs (fixed (length w)).
Proof.
  intro mem. pose proof (WinnerFocus.size mem).
  set (xs := focus w i 3). exists xs.
  destruct (@program w i 3 ltac:(lia) [2]) as [mask [low [_ hi]]].
  specialize (hi mem). fold xs in mask,low,hi.
  rewrite reveal, evaluates by apply WinnerFocus.width.
  cbn [code other peak vlevel_eval]. rewrite mask.
  assert (top : nth (length w) (xs ++ [2]) 0 = 2).
  { rewrite <- (WinnerFocus.width w i 3). apply nth_middle. }
  destruct (Nat.eqb_spec (length w) i);[lia|].
  cbn [vlevel_eval]. rewrite !top. split;[reflexivity|]. lia.
Qed.

Print Assumptions wf.
Print Assumptions evaluates.
Print Assumptions reveal.
Print Assumptions focus_constant.
Print Assumptions focus_slot.
