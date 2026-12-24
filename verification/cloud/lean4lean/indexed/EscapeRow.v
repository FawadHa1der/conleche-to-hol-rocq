(** A singleton observation is forced by dropping the charge on one axis. *)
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

From Joint Require Import EscapePrice.


Definition single d i xs := 0<nth i xs 0 /\ val xs (other d i)=0.
Definition empty d xs := forall j,j<d -> nth j xs 0=0.
Definition valid_zero h k u := vlevel_wf (width h k) u /\ val [] u=0.

Lemma exclude d i xs : (forall j,j<d -> j<>i -> nth j xs 0=0) ->
  val xs (other d i)=0.
Proof.
  induction d as [|d ih];intro all;[reflexivity|]. cbn [other].
  specialize (ih ltac:(intros;apply all;lia)).
  destruct (Nat.eqb_spec d i);[assumption|]. cbn [vlevel_eval].
  rewrite ih,all by lia. reflexivity.
Qed.

Lemma one d i xs j : single d i xs -> j<d -> 0<nth j xs 0 -> j=i.
Proof.
  intros [_ off] lt pos. destruct (Nat.eq_dec j i);[assumption|].
  pose proof (@included d i j xs lt n). lia.
Qed.

Lemma origin_empty d : empty d [].
Proof. intros j lt. rewrite nth_overflow by (cbn;lia). reflexivity. Qed.

Lemma quiet_empty h k p xs : 1<h -> empty (h+k) xs -> val xs (quiet h k p)=0.
Proof.
  intros many emp. rewrite amount,(@solitary h k xs 0 many ltac:(lia)
    (@exclude (h+k) 0 xs ltac:(intros;apply emp;lia))). apply toll_zero;[lia|assumption].
Qed.

Lemma loud_empty h k p xs : 0<h -> empty (S (h+k)) xs -> val xs (loud h k p)=0.
Proof.
  intros pos emp. unfold loud. cbn [vlevel_eval]. rewrite toll_zero,emp;try lia.
  intros;apply emp;lia.
Qed.

Lemma quiet_ok h k p : 1<h -> valid_zero h k (quiet h k p).
Proof.
  intro many. split.
  - split;[exact (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (toll_wf h k p))|].
    apply SignalRouteBoard.scoped,SignalRouteBoard.ok.
  - apply quiet_empty;[assumption|apply origin_empty].
Qed.

Lemma loud_ok h k p : 0<h -> valid_zero h k (loud h k p).
Proof.
  intro pos. split.
  - split;[exact (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (toll_wf h k p))|].
    unfold width. cbn. lia.
  - apply loud_empty;[assumption|apply origin_empty].
Qed.

Lemma negative h k n (a:machine n) p u :
  0<h -> solves h k a -> valid_zero h k u ->
  (forall xs,val xs (quiet h k p)<=val xs u) -> run a u<>true.
Proof.
  intros pos ok [wf zero] dom. rewrite (ok _ wf zero),(@SignalRoute.exact h k _ wf zero).
  intros [[i [lt free]]|[j [le free]]].
  - pose proof (dom (axis i)). pose proof (@peak_lower (h+k) (axis i) i lt).
    unfold axis in *. rewrite slot,Nat.eqb_refl in H0. unfold quiet in H.
    cbn [vlevel_eval] in H. pose proof (toll_peak h k p (spike i 1)). lia.
  - unfold route in free. cbv zeta in free. set (m:=val (line h k j 0) u) in free.
    specialize (dom (line h k j (S m))).
    rewrite amount,(@choose h k _ j le (proj2 (@direct h k j j _ pos le le) eq_refl)) in dom.
    unfold loud in dom. cbn [vlevel_eval] in dom. rewrite endpt in dom. lia.
Qed.

Lemma quiet_no h k n (a:machine n) p :
  1<h -> solves h k a -> run a (quiet h k p)<>true.
Proof.
  intros many ok. eapply (@negative h k n a p);[lia|assumption|now apply quiet_ok|].
  intro;apply le_n.
Qed.

Lemma loud_no h k n (a:machine n) p :
  0<h -> solves h k a -> run a (loud h k p)<>true.
Proof.
  intros pos ok. apply (@negative h k n a p);[assumption|assumption|now apply loud_ok|].
  intro xs. rewrite amount. destruct (active h k xs);[apply le_n|apply Nat.le_max_l].
Qed.

Lemma force_single h k n (a:machine n) u d i :
  solves h k a -> valid_zero h k u -> run a u<>true ->
  i<h+k -> d<=width h k ->
  (forall xs,empty d xs -> val xs u=0) ->
  (forall xs,val xs (other d i)<=val xs u) ->
  exists xs, In xs (transcript a u) /\ single d i xs.
Proof.
  intros ok [wf zero] no lt le empty_u dom.
  set (alt:=VLIMax u (other d i)).
  assert (sc:vlevel_wf (width h k) alt) by (split;[assumption|apply WinnerPeak.scoped;lia]).
  assert (orig:val [] alt=0).
  { unfold alt. cbn [vlevel_eval]. rewrite exclude;[reflexivity|intros;apply (@origin_empty d);lia]. }
  assert (yes:run a alt=true).
  { apply (ok _ sc orig),(@SignalRoute.exact h k _ sc orig). left. exists i. split;[lia|].
    unfold alt. cbn [vlevel_eval]. rewrite exclude;[reflexivity|]. intros j jlt ne.
    unfold axis. rewrite slot,(proj2 (Nat.eqb_neq _ _) ne). reflexivity. }
  destruct (@HiddenCount.separate n a u alt ltac:(congruence)) as [xs [mem diff]].
  exists xs. split;[assumption|]. specialize (dom xs). unfold alt in diff.
  cbn [vlevel_eval] in diff. unfold vlevel_imax_nat in diff.
  destruct (val xs (other d i)) eqn:e;[|lia]. split;[|assumption].
  destruct (Nat.eq_dec (nth i xs 0) 0);[|lia]. exfalso. apply diff. symmetry. apply empty_u.
  intros j small. destruct (Nat.eq_dec j i) as [->|ne];[assumption|].
  pose proof (@included d i j xs small ne). lia.
Qed.

Lemma loud_axis h k n (a:machine n) p i :
  0<h -> solves h k a -> i<h+k ->
  exists xs, In xs (transcript a (loud h k p)) /\ single (S (h+k)) i xs.
Proof.
  intros pos ok lt. apply (@force_single h k n a);try assumption.
  - now apply loud_ok.
  - now apply loud_no.
  - apply le_n.
  - intros;now apply loud_empty.
  - intro xs. pose proof (proj1 (WinnerPeak.bounds (S (h+k)) i xs)) as small.
    cbn [peak vlevel_eval] in small. unfold loud. cbn [vlevel_eval].
    pose proof (toll_peak h k p xs). lia.
Qed.

Print Assumptions quiet_ok.
Print Assumptions loud_ok.
Print Assumptions quiet_no.
Print Assumptions loud_no.
Print Assumptions force_single.
Print Assumptions loud_axis.
