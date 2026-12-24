(** Replay the two-sided accounting inside the promise. In
    particular the strategy need only handle the edited pairs and
    the rejection twins that remain members of this class. *)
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

From Joint Require Import OutputWorld.
From Joint Require OutputBudget.

From Joint Require Import OutputDetect.
From Joint Require GuardSignal GuardRay OutputCover.

From Joint Require OutputCount OutputPromise.
From Joint Require Import OutputMark OutputRepair OutputLower.

Section Decision.
Variables (h k n:nat) (t:strategy n).
Hypothesis pos : 0<h.
Hypothesis good : OutputPromise.solves h k t.

Theorem needed u z : steady h k u ->
  vlevel_wf (width h k) z -> (forall xs, val xs z<=S (val xs (base h k))) ->
  (exists xs, leap u (improved h k z) (S (width h k)) xs) ->
  OutputBudget.detects u (base h k) (paid h k t true) \/
  OutputBudget.detects (improved h k z) (out h k) (paid h k t false).
Proof.
  intros su wz upper witness.
  assert (applies : forall a b, (a=u \/ a=GuardRaise.shift u) ->
    (b=improved h k z \/ b=erased h k z) ->
    (result t a b=true <-> collapsed (env (h+k) a b))).
  { intros a b first second. apply good. right. exists u,z.
    exact (conj su (conj (conj wz upper) (conj first second))). }
  destruct su as [wu [le [live lower]]].
  destruct (@edited h k z wz) as [wi we].
  assert (hit : result t u (improved h k z)=true)
    by (apply (applies _ _ (or_introl eq_refl) (or_introl eq_refl));exact (@success h k u z pos wu wz le witness)).
  apply (@OutputBudget.saving _ _ _ _ n t u (improved h k z)
    (GuardRaise.shift u) (erased h k z) true true).
  - intros xs off. unfold low in off. apply Nat.eqb_eq in off. specialize (le xs). lia.
  - intros xs on. unfold low in on. apply Nat.eqb_neq in on.
    symmetry. apply GuardRaise.unchanged,live. lia.
  - intros xs more. unfold high in more. apply Nat.ltb_lt in more.
    rewrite cost in more. specialize (upper xs). unfold improved. cbn [vlevel_eval]. lia.
  - intros xs small. unfold high in small. apply Nat.ltb_ge in small.
    pose proof (pay h k xs). unfold improved,erased. cbn [vlevel_eval]. lia.
  - rewrite hit. intro yes. symmetry in yes.
    apply (proj1 (@MarkerLower.classify h k collapsed pos (or_introl eq_refl))).
    apply (@good _ _ (or_introl (conj eq_refl eq_refl))),yes.
  - intros _ eq. rewrite hit in eq. symmetry in eq.
    apply (@reject_low h k u _ wu wi). apply (applies _ _ (or_intror eq_refl) (or_introl eq_refl)),eq.
  - intros _ eq. rewrite hit in eq. symmetry in eq.
    apply (@reject_high h k u z wu wz lower upper). apply (applies _ _ (or_introl eq_refl) (or_intror eq_refl)),eq.
Qed.

Lemma input_needed u : steady h k u ->
  (exists xs, leap u (out h k) (S (width h k)) xs) ->
  OutputBudget.detects u (base h k) (paid h k t true).
Proof.
  intros ok [xs [lo hi]].
  assert (witness : exists ys, leap u (improved h k VLZero) (S (width h k)) ys).
  { exists xs. split;[exact lo|]. unfold improved. cbn [vlevel_eval]. lia. }
  destruct (@needed u VLZero ok I ltac:(intro;cbn;lia) witness) as [yes|[ys [_ ne]]].
  - assumption.
  - exfalso. apply ne. unfold improved. cbn [vlevel_eval]. lia.
Qed.

Lemma output_needed z : vlevel_wf (width h k) z ->
  (forall xs, val xs z<=S (val xs (base h k))) ->
  (exists xs, leap (base h k) z (S (width h k)) xs) ->
  exists xs, In xs (paid h k t false) /\ val xs (base h k)<val xs z.
Proof.
  intros wz cap [xs [lo hi]].
  assert (witness : exists ys, leap (base h k) (improved h k z) (S (width h k)) ys).
  { exists xs. split;[exact lo|]. unfold improved. cbn [vlevel_eval]. lia. }
  destruct (@needed _ z (stable h k) wz cap witness) as [[ys [_ ne]]|[ys [mem ne]]].
  - congruence.
  - exists ys. split;[assumption|].
    pose proof (pay h k ys) as le. rewrite cost in le.
    unfold improved in ne. cbn [vlevel_eval] in ne. lia.
Qed.

Theorem inputs : S (amount h k) <= length (paid h k t true).
Proof.
  apply GuardBound.extra.
  - apply input_needed;[now apply stable_drop|].
    exists (GuardLimit.point h). apply GuardDrop.repair.
  - intros label mem. apply input_needed;[now apply stable_old|].
    exact (@MarkerLower.repair h k label mem).
Qed.

Lemma outer_count :
  2*(2^h-1)*(2^k-1)<=length (filter (outside_on h k) (paid h k t false)).
Proof.
  rewrite <-OutputCount.outer_size.
  apply (@pack _ _ (fun w xs => code (width h k) xs=w) _
    (OutputCount.outer_nodup h k) ltac:(intros;congruence)).
  intros w mem.
  pose proof (proj1 (proj1 (OutputCount.outer_spec h k w) mem)) as len.
  destruct (@output_needed _ (@outer_scoped h k w len)
    (fun xs => proj1 (@outer_hit h k w xs len)) (@repair_outer h k w mem))
    as [xs [inset diff]].
  destruct (proj2 (@outer_hit h k w xs len) diff) as [eq live].
  exists xs. split;[|exact eq]. apply filter_In. split;[exact inset|].
  unfold outside_on. now apply negb_true_iff,Nat.eqb_neq.
Qed.

Lemma inner_count :
  2^h-2<=length (filter (fun xs => negb (outside_on h k xs)) (paid h k t false)).
Proof.
  rewrite <-OutputCount.inner_size.
  apply (@pack _ _ (fun w xs => code h xs=w) _
    (OutputCount.inner_nodup h) ltac:(intros;congruence)).
  intros w mem.
  pose proof (proj1 (proj1 (OutputCount.inner_spec h w) mem)) as len.
  destruct (@output_needed _ (@inner_scoped h k w len)
    (fun xs => proj1 (@inner_hit h k w xs len)) (@repair_inner h k w mem))
    as [xs [inset diff]].
  destruct (proj2 (@inner_hit h k w xs len) diff) as [eq quiet].
  exists xs. split;[|exact eq]. apply filter_In. split;[exact inset|].
  unfold outside_on. now rewrite quiet.
Qed.

Theorem outputs : 2*(2^h-1)*(2^k-1)+(2^h-2)<=length (paid h k t false).
Proof.
  rewrite <-(split_length h k (paid h k t false)).
  apply Nat.add_le_mono;[apply outer_count|apply inner_count].
Qed.

Theorem necessary : OutputPromise.price h k <= n.
Proof.
  unfold OutputPromise.price. pose proof inputs.
  pose proof outputs. pose proof (budget h k t). lia.
Qed.

End Decision.

Print Assumptions needed.
Print Assumptions inputs.
Print Assumptions outputs.
Print Assumptions necessary.
