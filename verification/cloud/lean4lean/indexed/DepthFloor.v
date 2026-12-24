(** The baseline and every one-winner repair need precisely the
    successor depth of the public output. Dropping the floor saves one
    level, and shifting to block the origin stays within the same bound. *)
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
From Joint Require Import PeakCuts.

From Joint Require PeakCount PeakSpectrum.

From Joint Require PeakBatch.

From Joint Require Import PeakEdit.

From Joint Require PeakPack PeakRepair.

From Joint Require PeakLower SignalRouteFast.

From Joint Require PeakMachine.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.

Definition limit h k := S (S (width h k)).

Lemma other_zero d i : depth (other d i)=0.
Proof.
  induction d as [|d ih];[reflexivity|].
  cbn [other]. destruct (d=?i);cbn [depth];now rewrite ih.
Qed.

Lemma marked_depth w z : depth (mark w z)=S (weight w + depth z).
Proof. induction w as [|[|] w ih];cbn [mark depth weight];lia. Qed.

Lemma masks_bound d ws : incl ws (words d) ->
  depth (WinnerErase.masks d ws)<=S d.
Proof.
  induction ws as [|w ws ih];intro sub.
  - cbn [WinnerErase.masks]. unfold SupportLadder.input. rewrite PeakCuts.add,peak0. lia.
  - pose proof (proj1 (lengths d w) (sub w (or_introl eq_refl))) as len.
    specialize (ih ltac:(intros z m;apply sub;now right)).
    pose proof (proj1 (sizes w)). cbn [WinnerErase.masks depth]. rewrite marked_depth,peak0. lia.
Qed.

Lemma edited d w i : depth (edit d w i)=S d.
Proof.
  assert (cap : depth (omit d w)<=S d).
  { unfold omit. apply masks_bound. intros z mem. apply in_remove in mem. tauto. }
  unfold edit. cbn [depth]. rewrite PeakCuts.add,other_zero,peak0. lia.
Qed.

Lemma baseline h k : depth (base h k)=limit h k.
Proof.
  unfold base,WindowWorld.base,wrap,floor,limit. cbn [depth].
  rewrite !gates,!numeral,!price,outer0. unfold width. lia.
Qed.

Lemma repaired h k t : depth (variant h k t)=limit h k.
Proof.
  destruct t as [[] [w i]];unfold variant,outer,inner,WindowWorld.change,
    WindowWorld.base,wrap,floor,limit;cbn [depth];
    rewrite !gates,!numeral,!price,outer0,edited;unfold width;lia.
Qed.

Lemma shifted h k u : depth u<=limit h k -> depth (GuardRaise.shift u)<=limit h k.
Proof. intro cap. unfold GuardRaise.shift,limit in *. cbn [depth]. lia. Qed.

(** Deleting the first zero query, or the final query when there is no
    zero, must leave enough probes to catch every ordinary repair and
    also the full-marker repair. *)
Section Lower.
Variables (h k D n:nat) (a:machine n) (P:VEnv -> Prop).
Hypothesis pos : 0<h.
Hypothesis room : limit h k<=D.
Hypothesis choice : goal h k P.
Hypothesis ok : forall u, vlevel_wf (width h k) u -> depth u<=D ->
  (run a u=true <-> P (env (h+k) u (out h k))).

Lemma needed u : GuardBound.bounded h k u -> depth u<=limit h k ->
  (forall xs, 0<val xs (base h k) -> 0<val xs u) ->
  P (env (h+k) u (out h k)) ->
  exists xs, In xs (GuardBudget.probes a (base h k)) /\ val xs u<>val xs (base h k).
Proof.
  intros [wf low] dep live yes.
  assert (hit : run a u=true) by (apply (@ok _ wf ltac:(lia)),yes).
  apply (@GuardBudget.saving n a (base h k) u (GuardRaise.shift u) low).
  - intros xs high. symmetry. apply GuardRaise.unchanged,live,high.
  - rewrite hit. intro eq. apply (proj1 (@MarkerLower.classify h k P pos choice)).
    apply (@ok _ (proj1 (formed_all h k [] 0)) ltac:(rewrite baseline;exact room)). now symmetry.
  - rewrite hit. intro eq. apply (@GuardRaise.fails h k u P choice wf).
    apply (@ok _ (GuardRaise.scoped wf) (Nat.le_trans _ _ _ (@shifted h k u dep) room)).
    now symmetry.
Qed.

Theorem lower : amount h k+2<=n.
Proof.
  assert (saved : S (amount h k)<=length (GuardBudget.probes a (base h k))).
  { apply GuardBound.extra.
    - assert (bound : GuardBound.bounded h k (GuardDrop.drop h k))
        by exact (conj (GuardDrop.scoped h k) (GuardDrop.below h k)).
      apply (needed bound).
      + rewrite shallow. unfold limit. lia.
      + intro xs. exact (@GuardRaise.extra h k xs pos).
      + apply (@GuardBound.criterion h k _ P pos choice bound).
        exists (GuardLimit.point h). apply GuardDrop.repair.
    - intros t label.
      assert (member : candidate h k (variant h k t)) by (right;exists t;auto).
      apply (@needed _ (conj (scoped member) (MarkerModel.below h k t))).
      + rewrite repaired. apply Nat.le_refl.
      + intro xs. exact (@GuardRaise.old h k t xs pos).
      + exact (proj2 (@MarkerLower.classify h k P pos choice) t label). }
  rewrite GuardBudget.size in saved. lia.
Qed.
End Lower.

Theorem necessary h k D n (a:machine n) : 0<h -> limit h k<=D ->
  (forall u, vlevel_wf (width h k) u -> depth u<=D ->
    (run a u=true <-> total h k u)) -> amount h k+2<=n.
Proof.
  intros pos room ok. exact (@lower h k D n a collapsed pos room (or_introl eq_refl) ok).
Qed.

(** Successor depth counts syntax even in an imax arm disabled at
    every valuation. Padding that arm changes neither the machine path
    nor the crossing or escape conditions. *)
Definition pad D u := VLMax u (VLIMax (strat_numeral D) VLZero).

Lemma pad_scoped d D u : vlevel_wf d u -> vlevel_wf d (pad D u).
Proof.
  intro wf. exact (conj wf (conj (vlevel_wf_mono _ (Nat.le_0_l d) (strat_numeral_wf D)) I)).
Qed.

Lemma pad_depth D u : depth u<=D -> depth (pad D u)=D.
Proof. intro le. unfold pad. cbn [depth]. rewrite numeral. lia. Qed.

Lemma pad_eval D u xs : val xs (pad D u)=val xs u.
Proof. unfold pad. cbn [vlevel_eval vlevel_imax_nat]. apply Nat.max_0_r. Qed.

Lemma pad_run D n (a:machine n) u : run a (pad D u)=run a u.
Proof.
  induction a as [b|n xs next ih];[reflexivity|]. cbn [run]. rewrite pad_eval. apply ih.
Qed.

Lemma pad_total h k D u : vlevel_wf (width h k) u ->
  (total h k (pad D u) <-> total h k u).
Proof.
  intro wf. unfold PeakMachine.total,env.
  pose proof (proj2 (proj2 (proj2 (formed_all h k [] 0)))) as wo.
  pose proof (@valid_one (h+k) u (out h k) wf wo) as valid.
  pose proof (@valid_one (h+k) (pad D u) (out h k) (pad_scoped D wf) wo) as extended.
  rewrite (collapse_exact extended),(collapse_exact valid). unfold totalb.
  rewrite !andb_true_iff,(all_spec extended),(all_spec valid),
    (escape_spec extended),(escape_spec valid).
  unfold SharedSearch.crosses,SharedSearch.escapes,SharedSearch.witness,SharedLevel.leap,SharedLevel.gap. cbv beta. setoid_rewrite pad_eval. reflexivity.
Qed.

Theorem padding h k D n (a:machine n) :
  (forall u, vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) <->
  (forall u, vlevel_wf (width h k) u -> depth u<=D ->
    (run a u=true <-> total h k u)).
Proof.
  split;intros ok u wf dep.
  - rewrite <-(pad_run D a u),<-(@pad_total h k D u wf).
    apply ok;[now apply pad_scoped|now apply pad_depth].
  - apply ok;[assumption|lia].
Qed.

Theorem exact_depth h k D n (a:machine n) : 0<h -> limit h k<=D ->
  (forall u, vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) -> amount h k+2<=n.
Proof.
  intros pos room ok. apply (@necessary h k D n a pos room).
  now apply (proj1 (@padding h k D n a)).
Qed.

Print Assumptions other_zero.
Print Assumptions marked_depth.
Print Assumptions masks_bound.
Print Assumptions edited.
Print Assumptions baseline.
Print Assumptions repaired.
Print Assumptions shifted.
Print Assumptions needed.
Print Assumptions lower.
Print Assumptions necessary.
Print Assumptions pad_scoped.
Print Assumptions pad_depth.
Print Assumptions pad_eval.
Print Assumptions pad_run.
Print Assumptions pad_total.
Print Assumptions padding.
Print Assumptions exact_depth.
