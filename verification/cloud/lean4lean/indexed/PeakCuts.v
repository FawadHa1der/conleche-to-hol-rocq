(** Only two nontrivial cuts remain after the origin. Crossings on a
    missing-marker support at the first cut propagate past the second. *)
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
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

From Joint Require MarkerLower.
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise
  GuardSignal GuardRank GuardRay GuardOrigin GuardRaised GuardBlock GuardFocus GuardMachine.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).

Lemma peak0 d : depth (peak d)=0.
Proof. induction d;[reflexivity|]. cbn [peak depth]. now rewrite IHd. Qed.

Lemma add d z : depth (bump d z)=d+depth z.
Proof. induction d;[reflexivity|]. cbn [bump depth]. rewrite IHd. lia. Qed.

Lemma price d : depth (reference d)=S d.
Proof. unfold reference,SupportLadder.input. cbn [depth]. rewrite add,peak0. lia. Qed.

Lemma gates h z : depth (gate h z)=depth z.
Proof. induction h;[reflexivity|]. cbn [gate depth]. lia. Qed.

Lemma numeral d : depth (strat_numeral d)=d.
Proof. induction d;cbn;congruence. Qed.

Lemma outer0 h k : depth (outside h k)=0.
Proof. induction k;[reflexivity|]. cbn [outside depth]. lia. Qed.

Lemma deep h k : depth (out h k)=ccut h k.
Proof.
  unfold out,WindowWorld.out,WindowWorld.base,wrap,floor. cbn [depth].
  rewrite !gates,!numeral,!price,outer0. cbn [depth]. unfold width. lia.
Qed.

Lemma shallow h k : depth (GuardDrop.drop h k)=bcut h k.
Proof.
  unfold GuardDrop.drop. cbn [depth]. rewrite !price,outer0. unfold width. lia.
Qed.

Lemma part h k xs : code h xs<>repeat true h ->
  val xs (out h k) = Nat.max (bcut h k) (val xs (GuardDrop.drop h k)).
Proof.
  intro miss. pose proof (GuardDrop.covers h xs).
  pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) miss).
  pose proof (proj2 (SupportWeight.signal h xs (strat_numeral (ccut h k))) miss).
  unfold out,WindowWorld.out,WindowWorld.base,wrap,floor,GuardDrop.drop.
  cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
Qed.

Lemma grow h k u xs : code h xs<>repeat true h ->
  leap u (out h k) (bcut h k) xs ->
  leap u (out h k) (ccut h k) (map (raise 1) xs).
Proof.
  intros miss [lo hi]. rewrite (@part h k xs miss) in hi.
  assert (test : leap u (GuardDrop.drop h k) (bcut h k) xs) by (split;lia).
  destruct (leap_raise 1 (Nat.eq_le_incl _ _ (shallow h k)) test) as [a b].
  set (ys:=map (raise 1) xs) in *.
  pose proof (GuardDrop.below h k ys).
  unfold leap,out,base,WindowWorld.out in *. cbn [vlevel_eval] in *. split;lia.
Qed.

Definition hit h k u n := exists xs, leap u (out h k) n xs.
Definition top h k u := at_number (env (h+k) u (out h k)) (S (ccut h k)).

Lemma crosses_hit h k u n :
  crosses (fun _=>u) [(nameF,out h k)] n <-> hit h k u n.
Proof.
  split.
  - intros (m & v & xs & [eq|[]] & ok). injection eq as <- <-. now exists xs.
  - intros [xs ok]. exists nameF,(out h k),xs. now split;[left|].
Qed.

Theorem top_iff h k u : vlevel_wf (width h k) u ->
  (top h k u <-> GuardRank.rank h k (env (h+k) u (out h k)) /\ hit h k u (ccut h k)).
Proof.
  intro wf. unfold top,GuardRank.rank,env. rewrite <-crosses_hit.
  pose proof (@valid_one (h+k) u (out h k) wf (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
  rewrite !(rank_exact ok). split.
  - intro yes. split;[intros;apply yes;lia|apply yes;lia].
  - intros [low last] n lt. destruct (Nat.eq_dec n (ccut h k)) as [->|ne];[assumption|apply low;lia].
Qed.

Print Assumptions deep.
Print Assumptions shallow.
Print Assumptions part.
Print Assumptions grow.
Print Assumptions top_iff.
