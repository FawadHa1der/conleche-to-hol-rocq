(** Two types of questions cannot expose any of our repairs. An
    input question returning zero on the reference can distinguish
    the lower-cut blocker. An output question returning strictly
    more than the floor and reference input can distinguish the
    bounded-gap blocker. Reserve one of each in the worst case. *)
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

Definition low h k xs := val xs (base h k)=?0.
Definition high h k xs := val xs (floor_only h k) <? val xs (out h k).

Definition paid h k n (t:strategy n) side :=
  OutputBudget.probes (base h k) (out h k) (low h k) (high h k) t true true side.

Lemma budget h k n (t:strategy n) :
  length (paid h k t true)+length (paid h k t false) <= n-2.
Proof. apply OutputBudget.size. Qed.

Definition steady h k u := vlevel_wf (width h k) u /\
  (forall xs, val xs u<=val xs (base h k)) /\
  (forall xs, 0<val xs (base h k) -> 0<val xs u) /\
  (forall xs, val xs (base h k)<=val xs u+S (S (width h k))).

Lemma stable h k : steady h k (base h k).
Proof. split;[exact (proj1 (formed_all h k [] 0))|]. repeat split;intros;lia. Qed.

Lemma stable_drop h k : 0<h -> steady h k (GuardDrop.drop h k).
Proof.
  intro pos. split;[apply GuardDrop.scoped|]. split;[apply GuardDrop.below|].
  split;[intro xs;apply GuardRaise.extra,pos|]. intro xs.
  pose proof (WindowGuard.cap h xs (strat_numeral (S (S (width h k))))) as cap.
  rewrite strat_numeral_eval in cap. pose proof (GuardDrop.covers h xs).
  unfold GuardDrop.drop,base,WindowWorld.base,wrap,floor. cbn [vlevel_eval]. lia.
Qed.

Lemma stable_old h k t : 0<h -> In t (tickets h k) -> steady h k (variant h k t).
Proof.
  intros pos mem.
  split;[apply scoped;right;exists t;auto|]. split;[apply below|].
  split;[intro xs;apply GuardRaise.old,pos|].
  intro xs. destruct t as [[] [w i]].
  - pose proof (MarkerRepair.one_unit (width h k) w i xs).
    unfold variant,outer,base,WindowWorld.change,WindowWorld.base,wrap.
    cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (val xs (outside h k));lia.
  - pose proof (MarkerRepair.one_unit h w i xs).
    unfold variant,inner,base. cbn [vlevel_eval]. lia.
Qed.

Section Decision.
Variables (h k n:nat) (t:strategy n).
Hypothesis pos : 0<h.
Hypothesis good : WinnerGame.solves (h+k) t.

Theorem needed u z : steady h k u ->
  vlevel_wf (width h k) z -> (forall xs, val xs z<=S (val xs (base h k))) ->
  (exists xs, leap u (improved h k z) (S (width h k)) xs) ->
  OutputBudget.detects u (base h k) (paid h k t true) \/
  OutputBudget.detects (improved h k z) (out h k) (paid h k t false).
Proof.
  intros [wu [le [live lower]]] wz upper witness.
  destruct (@edited h k z wz) as [wi we].
  assert (hit : result t u (improved h k z)=true)
    by (apply (@good _ _ wu wi);exact (@success h k u z pos wu wz le witness)).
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
    apply (@good _ _ (proj1 (stable h k)) (public_scoped h k)),yes.
  - intros _ eq. rewrite hit in eq. symmetry in eq.
    apply (@reject_low h k u _ wu wi). apply (@good _ _ (GuardRaise.scoped wu) wi),eq.
  - intros _ eq. rewrite hit in eq. symmetry in eq.
    apply (@reject_high h k u z wu wz lower upper). apply (@good _ _ wu we),eq.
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

End Decision.

Print Assumptions budget.
Print Assumptions stable.
Print Assumptions stable_drop.
Print Assumptions stable_old.
Print Assumptions needed.
Print Assumptions input_needed.
Print Assumptions output_needed.
Print Assumptions inputs.
