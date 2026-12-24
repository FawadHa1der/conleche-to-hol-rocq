(** Independent edits of the output level preserve both the lower
    crossings at the origin and the escape ray. Conversely, erasing
    the escape signal from each edited pair leaves a bounded gap. *)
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

Definition improved h k z := VLMax (out h k) z.
Definition floor_only h k := VLMax (strat_numeral (S (width h k))) (base h k).
Definition erased h k z := VLMax (floor_only h k) z.

Lemma public_scoped h k : vlevel_wf (width h k) (out h k).
Proof. exact (proj2 (proj2 (proj2 (formed_all h k [] 0)))). Qed.

Lemma pay h k xs : val xs (floor_only h k)<=val xs (out h k).
Proof.
  unfold floor_only,out,base,WindowWorld.out. cbn [vlevel_eval]. lia.
Qed.

Lemma cost h k xs : val xs (floor_only h k)=
  Nat.max (S (width h k)) (val xs (base h k)).
Proof. unfold floor_only. cbn [vlevel_eval]. now rewrite strat_numeral_eval. Qed.

Lemma edited h k z : vlevel_wf (width h k) z ->
  vlevel_wf (width h k) (improved h k z) /\ vlevel_wf (width h k) (erased h k z).
Proof.
  intro wf. split;split;try assumption;[apply public_scoped|].
  split;[|apply (proj1 (formed_all h k [] 0))].
  exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _)).
Qed.

Lemma success h k u z : 0<h -> vlevel_wf (width h k) u -> vlevel_wf (width h k) z ->
  (forall xs, val xs u<=val xs (base h k)) ->
  (exists xs, leap u (improved h k z) (S (width h k)) xs) ->
  collapsed (env (h+k) u (improved h k z)).
Proof.
  intros pos wu wz le [xs cut]. set (v:=improved h k z) in *.
  pose proof (@valid_one (h+k) u v wu (proj1 (@edited h k z wz))) as ok.
  assert (inc : forall ys, val ys (out h k)<=val ys v)
    by (intro ys;unfold v,improved;cbn [vlevel_eval];lia).
  unfold env. rewrite (collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok).
  split.
  - intro b. destruct (Nat.lt_trichotomy b (S (width h k))) as [lt|[->|gt]].
    + exists nameF,v,[]. split;[now left|]. split.
      * pose proof (@MarkerWorld.low h k pos). specialize (le []). lia.
      * pose proof (pay h k []). rewrite cost in H. specialize (inc []). lia.
    + exists nameF,v,xs. now split;[left|].
    + destruct (MarkerWorld.rises h k (S b)) as [ys [lo hi]].
      exists nameF,v,ys. split;[now left|]. specialize (le ys). specialize (inc ys). split;lia.
  - destruct (MarkerWorld.rises h k (S (S (S (width h k))+depth v))) as [ys [lo hi]].
    exists nameF,v,ys. split;[now left|]. specialize (le ys). specialize (inc ys).
    unfold gap. lia.
Qed.

Lemma reject_low h k u v : vlevel_wf (width h k) u -> vlevel_wf (width h k) v ->
  ~collapsed (env (h+k) (GuardRaise.shift u) v).
Proof.
  intros wu wv. unfold env.
  pose proof (@valid_one (h+k) _ v (GuardRaise.scoped wu) wv) as ok.
  rewrite (collapse_exact ok). unfold totalb. rewrite andb_true_iff,(all_spec ok).
  intros [yes _]. destruct (yes 0) as (n & w & xs & _ & lo & _).
  change (Nat.max 1 (val xs u)<=0) in lo. lia.
Qed.

Lemma bounded_gap d u v n : vlevel_wf (S d) u -> vlevel_wf (S d) v ->
  (forall xs, val xs v<=val xs u+n) -> ~collapsed (env d u v).
Proof.
  intros wu wv cap. unfold env. pose proof (@valid_one d u v wu wv) as ok.
  rewrite (collapse_exact ok). unfold totalb. rewrite andb_true_iff,(escape_spec ok).
  intros [_ (a & w & xs & [eq|[]] & big)]. injection eq as <- <-.
  set (b:=val xs u). set (t:=S (depth u)+n).
  specialize (cap (map (pulse b t) xs)).
  pose proof (proj1 (proj2 (pulsed b t xs u)) (le_n _)).
  pose proof (proj2 (proj2 (pulsed b t xs v)) big).
  unfold t in *. lia.
Qed.

Lemma reject_high h k u z : vlevel_wf (width h k) u -> vlevel_wf (width h k) z ->
  (forall xs, val xs (base h k)<=val xs u + S (S (width h k))) ->
  (forall xs, val xs z<=S (val xs (base h k))) ->
  ~collapsed (env (h+k) u (erased h k z)).
Proof.
  intros wu wz lower upper.
  apply (@bounded_gap _ _ _ (S (S (S (width h k)))) wu (proj2 (@edited h k z wz))).
  intro xs. specialize (lower xs). specialize (upper xs).
  unfold erased. cbn [vlevel_eval]. rewrite cost. lia.
Qed.

Print Assumptions public_scoped.
Print Assumptions pay.
Print Assumptions cost.
Print Assumptions edited.
Print Assumptions success.
Print Assumptions reject_low.
Print Assumptions bounded_gap.
Print Assumptions reject_high.
