(** With a single marker the empty marker support is maximal on
    the quiet face. Precisely one more question is necessary. *)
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

From Joint Require Import OutputWorld.
From Joint Require GuardSignal OutputCover OutputLower OutputExact.

Definition unit k := GuardSignal.ray 0 (1+k) (S (S (width 1 k))).
Definition probe k := unit k :: OutputCover.batch 1 k.

Lemma unit_at k i : nth i (unit k) 0=
  if i=?1+k then S (S (width 1 k)) else 0.
Proof. unfold unit. rewrite GuardSignal.blocks. reflexivity. Qed.

Lemma cost_zero k : val (unit k) (base 1 k)=0.
Proof.
  assert (quiet : val (unit k) (outside 1 k)=0).
  { apply GuardSignal.outside_zero. intros i span. rewrite unit_at.
    destruct (Nat.eqb_spec i (1+k));lia. }
  unfold base,WindowWorld.base,wrap,floor,reference.
  cbn [vlevel_eval gate peak]. rewrite quiet,unit_at. reflexivity.
Qed.

Lemma only k xs : val xs (base 1 k)<=S (width 1 k) ->
  code 1 xs<>repeat true 1 /\ nth 0 xs 0=0.
Proof.
  intro lo. assert (miss : code 1 xs<>repeat true 1)
    by (intro full;pose proof (proj1 (@GuardLimit.open_at 1 k xs full));lia).
  split;[assumption|]. destruct (Nat.eq_dec (nth 0 xs 0) 0);[assumption|].
  exfalso. apply miss,GuardLimit.full. intros i lt. replace i with 0 by lia. lia.
Qed.

Lemma cover k v : vlevel_wf (width 1 k) v ->
  (exists xs, leap (base 1 k) v (S (width 1 k)) xs) <->
  exists ys, In ys (probe k) /\ S (width 1 k)<val ys v.
Proof.
  intro wf. split.
  - intros [x cut]. pose proof (@leap_clip (base 1 k) v _ x cut) as clipped.
    set (xs:=map (clip (S (width 1 k))) x) in *.
    destruct clipped as [lo hi]. destruct (@only k xs lo) as [miss quiet].
    destruct (Nat.eq_dec (val xs (outside 1 k)) 0) as [off|on].
    + exists (unit k). split;[now left|].
      eapply Nat.lt_le_trans;[exact hi|]. apply (@OutputCover.shrink _ _ _ _ wf).
      intros i lt. rewrite unit_at. destruct (Nat.eqb_spec i (1+k)).
      * unfold xs. rewrite map_zero by reflexivity. unfold clip. lia.
      * destruct (Nat.eq_dec i 0) as [->|ne];[lia|].
        pose proof (proj1 (GuardSignal.outside_zero _ _ _) off i ltac:(unfold width in lt;lia)). lia.
    + exists (OutputCover.point_outer 1 k (code (width 1 k) xs)). split.
      * right. unfold OutputCover.batch. apply in_app_iff. left. apply in_map.
        apply OutputCount.outer_spec. destruct (masks 1 k xs) as [a b].
        fold (width 1 k) in a,b. rewrite code_length,a. tauto.
      * eapply Nat.lt_le_trans;[exact hi|]. apply (@OutputCover.shrink _ _ _ _ wf).
        intros i lt. unfold OutputCover.point_outer. rewrite app_nil_r.
        apply OutputCover.raise_slots;[apply OutputCover.radius|assumption].
        unfold base,WindowWorld.base,wrap in lo. cbn [vlevel_eval] in lo.
        unfold vlevel_imax_nat in lo. destruct (val xs (outside 1 k));lia.
  - intros [ys [[<-|mem] hi]].
    + exists (unit k). split;[rewrite cost_zero;lia|assumption].
    + exists ys. split;[|exact hi]. unfold OutputCover.batch in mem.
      apply in_app_iff in mem as [m|m];apply in_map_iff in m as [w [<- valid]].
      * now apply OutputCover.allowed_outer.
      * now apply OutputCover.allowed_inner.
Qed.

Lemma exposed k n (t:machine n) : OutputExact.solves 1 k t ->
  exists xs, In xs (transcript t (out 1 k)) /\ val xs (outside 1 k)=0.
Proof.
  intro ok. set (z:=VLParam (1+k)).
  assert (wf : vlevel_wf (width 1 k) z) by exact (le_n _).
  assert (changed : run t (improved 1 k z)<>run t (out 1 k)).
  { intro eq. assert (no : run t (out 1 k)<>true).
    { rewrite (@ok _ (public_scoped 1 k)). intros [ys cut]. exact (@MarkerWorld.misses 1 k ys cut). }
    apply no. rewrite <-eq. apply (@ok _ (proj1 (@edited 1 k z wf))).
    exists (unit k). split;[rewrite cost_zero;lia|].
    unfold improved,z. cbn [vlevel_eval]. rewrite unit_at,Nat.eqb_refl. lia. }
  destruct (HiddenCount.separate changed) as [xs [mem ne]].
  exists xs. split;[exact mem|].
  pose proof (@included (width 1 k) (width 1 k) (1+k) xs
    ltac:(unfold width;lia) ltac:(unfold width;lia)).
  pose proof (proj1 (bounds (width 1 k) (width 1 k) xs)).
  pose proof (GuardDrop.covers (width 1 k) xs).
  unfold improved,z,out,WindowWorld.out,WindowWorld.base,wrap in ne.
  cbn [vlevel_eval] in ne. unfold vlevel_imax_nat in ne.
  destruct (val xs (outside 1 k));lia.
Qed.

Theorem lower k n (t:machine n) : OutputExact.solves 1 k t ->
  S (2*(2^k-1))<=n.
Proof.
  intro ok. pose proof (@OutputExact.outer_count 1 k n t ok) as charge.
  pose proof (OutputLower.split_length 1 k (transcript t (out 1 k))) as len.
  destruct (@exposed k n t ok) as [xs [mem off]].
  assert (more : In xs (filter (fun x => negb (OutputLower.outside_on 1 k x))
    (transcript t (out 1 k)))).
  { apply filter_In. split;[assumption|]. unfold OutputLower.outside_on. now rewrite off. }
  apply in_split in more as [l [r eq]]. rewrite eq,length_app,HiddenCount.size in len.
  replace (2*(2^1-1)) with 2 in charge by reflexivity. cbn [length] in len. lia.
Qed.

Theorem exact k n :
  ((exists a:machine n, OutputExact.solves 1 k a) <-> S (2*(2^k-1))<=n).
Proof.
  split.
  - intros [a ok]. exact (@lower k n a ok).
  - assert (size : length (probe k)=S (2*(2^k-1))).
    { unfold probe. cbn [length]. rewrite OutputCover.count,Nat.add_0_r. reflexivity. }
    rewrite <-size. intro bound. induction bound as [|n le [a ok]].
    + exists (OutputExact.scan (S (width 1 k)) (probe k) false).
      intros v wf. rewrite OutputExact.scanned,(@cover k v wf). intuition discriminate.
    + exists (query [] (fun _=>a)). exact ok.
Qed.

Print Assumptions cost_zero.
Print Assumptions cover.
Print Assumptions exposed.
Print Assumptions lower.
Print Assumptions exact.
