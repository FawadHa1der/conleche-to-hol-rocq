(** With fixed input r and arbitrary hidden output, the support
    count alone is sharp for finding a crossing of b when h>=2. *)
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
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise.

From Joint Require OutputCount.
From Joint Require Import OutputMark.

From Joint Require Import OutputWorld OutputRepair.
From Joint Require OutputCover.
From Joint Require Import OutputLower.

Definition solves h k n (a:machine n) :=
  forall v, vlevel_wf (width h k) v ->
    (run a v=true <-> exists xs, leap (base h k) v (S (width h k)) xs).

Section Necessary.
Variables (h k n:nat) (t:machine n).
Hypothesis good : solves h k t.

Lemma required z : vlevel_wf (width h k) z ->
  (forall xs, val xs z<=S (val xs (base h k))) ->
  (exists xs, leap (base h k) z (S (width h k)) xs) ->
  exists xs, In xs (transcript t (out h k)) /\ val xs (base h k)<val xs z.
Proof.
  intros wz _ [xs [lo hi]].
  assert (changed : run t (improved h k z)<>run t (out h k)).
  { intro eq. assert (no : run t (out h k)<>true).
    { rewrite (@good _ (public_scoped h k)). intros [ys cut]. exact (@MarkerWorld.misses h k ys cut). }
    apply no. rewrite <-eq. apply (@good _ (proj1 (@edited h k z wz))).
    exists xs. split;[assumption|]. unfold improved. cbn [vlevel_eval]. lia. }
  destruct (HiddenCount.separate changed) as [ys [mem ne]]. exists ys. split;[assumption|].
  pose proof (pay h k ys) as le. rewrite cost in le.
  unfold improved in ne. cbn [vlevel_eval] in ne. lia.
Qed.

Lemma outer_count :
  2*(2^h-1)*(2^k-1)<=length (filter (outside_on h k) (transcript t (out h k))).
Proof.
  rewrite <-OutputCount.outer_size.
  apply (@pack _ _ (fun w xs => code (width h k) xs=w) _
    (OutputCount.outer_nodup h k) ltac:(intros;congruence)).
  intros w mem.
  pose proof (proj1 (proj1 (OutputCount.outer_spec h k w) mem)) as len.
  destruct (@required _ (@outer_scoped h k w len)
    (fun xs => proj1 (@outer_hit h k w xs len)) (@repair_outer h k w mem))
    as [xs [inset diff]].
  destruct (proj2 (@outer_hit h k w xs len) diff) as [eq live].
  exists xs. split;[|exact eq]. apply filter_In. split;[exact inset|].
  unfold outside_on. now apply negb_true_iff,Nat.eqb_neq.
Qed.

Lemma inner_count :
  2^h-2<=length (filter (fun xs => negb (outside_on h k xs)) (transcript t (out h k))).
Proof.
  rewrite <-OutputCount.inner_size.
  apply (@pack _ _ (fun w xs => code h xs=w) _
    (OutputCount.inner_nodup h) ltac:(intros;congruence)).
  intros w mem.
  pose proof (proj1 (proj1 (OutputCount.inner_spec h w) mem)) as len.
  destruct (@required _ (@inner_scoped h k w len)
    (fun xs => proj1 (@inner_hit h k w xs len)) (@repair_inner h k w mem))
    as [xs [inset diff]].
  destruct (proj2 (@inner_hit h k w xs len) diff) as [eq quiet].
  exists xs. split;[|exact eq]. apply filter_In. split;[exact inset|].
  unfold outside_on. now rewrite quiet.
Qed.

Lemma sampled : 2*(2^h-1)*(2^k-1)+(2^h-2)<=length (transcript t (out h k)).
Proof.
  rewrite <-(split_length h k (transcript t (out h k))).
  apply Nat.add_le_mono;[apply outer_count|apply inner_count].
Qed.

Theorem lower : 2*(2^h-1)*(2^k-1)+(2^h-2)<=n.
Proof. rewrite <-(HiddenCount.size t (out h k)). apply sampled. Qed.

End Necessary.

Fixpoint scan b (qs:list (list nat)) hit : machine (length qs) :=
  match qs with
  | [] => stop hit
  | xs::tail => query xs (fun x => scan b tail (hit || (b <? x)))
  end.

Theorem fixed b qs hit v : transcript (scan b qs hit) v=qs.
Proof. revert hit. induction qs;intro hit;cbn [scan transcript];[reflexivity|now rewrite IHqs]. Qed.

Theorem scanned b qs hit v :
  run (scan b qs hit) v=true <-> hit=true \/ exists xs, In xs qs /\ b<val xs v.
Proof.
  revert hit. induction qs as [|xs qs ih];intro hit;cbn [scan run In].
  - firstorder.
  - rewrite ih,orb_true_iff,Nat.ltb_lt. split.
    + intros [[a|bigger]|[ys [m gt]]];[auto|right;exists xs;auto|right;exists ys;auto].
    + intros [a|[ys [[<-|m] gt]]];[auto|auto|right;exists ys;auto].
Qed.

Theorem exact h k n : 2<=h ->
  ((exists a:machine n, solves h k a) <->
    2*(2^h-1)*(2^k-1)+(2^h-2)<=n).
Proof.
  intro many. split.
  - intros [a ok]. exact (@lower h k n a ok).
  - rewrite <-OutputCover.count. intro bound.
    induction bound as [|n le [a ok]].
    + exists (scan (S (width h k)) (OutputCover.batch h k) false).
      intros v wf. rewrite scanned,(@OutputCover.cover h k v many wf). intuition discriminate.
    + exists (query [] (fun _=>a)). exact ok.
Qed.

Print Assumptions required.
Print Assumptions lower.
Print Assumptions fixed.
Print Assumptions scanned.
Print Assumptions exact.
