(** At depth U+1, the signal probe for each outside coordinate
    doubles as one half of a pair of tests for ordinary winners. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

Local Abbreviation point := GuardLimit.point.
Local Abbreviation amount := MarkerSplit.charge.
From Joint Require Import TripleRow TripleShape TriplePack.
From Joint Require PeakSplit.
Local Abbreviation budget h k := (S (width h k)).
Local Abbreviation limit h k := (S (S (budget h k))).
Local Abbreviation low := GuardCover.readout.
Local Abbreviation tags := MarkerCount.tickets.
Local Abbreviation oracle := FilterReuse.oracle.

From Joint Require Import DeepRoster.
From Joint Require DeepSide DeepLower.

Definition ray h k j := line h k j (limit h k).
Definition checks h k :=
  [] :: plain_rows h k ++ map (DeepSide.high h k) (indices k) ++ map (ray h k) (indices (S k)).
Definition pair h k (g:oracle) j :=
  let y:=g (DeepSide.high h k j) in let z:=g (ray h k j) in
  let a:=limit h k+2 in let d:=limit h k+budget h k-1 in
  ((y<=?a) && (z<=?d) && (budget h k <? val (low h k (sidewin h k j)) (out h k))) ||
  ((z<=?a) && (y<=?d) && (budget h k <? val (low h k (pulsewin h k j)) (out h k))).
Definition decide h k (g:oracle) :=
  (g []=?0) &&
  (scan (plain_rows h k) g (wins h k) || existsb (pair h k g) (indices k)) &&
  (scan (plain_rows h k) g (flagged h k) ||
    existsb (fun j=>g (ray h k j)<?limit h k) (indices (S k))).

Lemma see h k u g : knows u (checks h k) g ->
  knows u (plain_rows h k) g /\
  (forall j, j<k -> g (DeepSide.high h k j)=val (DeepSide.high h k j) u) /\
  (forall j, j<=k -> g (ray h k j)=val (ray h k j) u).
Proof.
  intro same. split;[intros x mem;apply same;right;now apply in_or_app;left|].
  split;intros j lt;apply same;right;apply in_or_app;right;apply in_or_app;
    [left|right];apply in_map,in_seq;lia.
Qed.

Lemma some_iff (P Q:nat->Prop) : (forall j,P j<->Q j) -> (ex P <-> ex Q).
Proof. intro ok;split;intros [j m];exists j;now apply ok. Qed.

Lemma pairs h k u g : 0<h -> depth u<=budget h k -> knows u (checks h k) g ->
  (scan (plain_rows h k) g (wins h k) || existsb (pair h k g) (indices k)=true <->
    hit h k u (budget h k)).
Proof.
  intros pos dep ok. destruct (see ok) as (fixed & highs & rays).
  rewrite (@recovers h k _ _ pos fixed),orb_true_iff,existsb_exists.
  apply or_iff_compat_l. apply some_iff. intro j.
  destruct (in_dec Nat.eq_dec j (indices k)) as [mem|miss];[|tauto].
  apply in_seq in mem. assert (lt:j<k) by lia.
  unfold pair. rewrite highs,rays by lia. unfold ray.
  rewrite orb_true_iff,!andb_true_iff,!Nat.leb_le,!Nat.ltb_lt.
  unfold leap. rewrite (@DeepSide.side h k j u lt dep),(@DeepSide.pulse h k j u lt dep).
  reflexivity.
Qed.

Lemma route h k u g : vlevel_wf (width h k) u -> depth u<=budget h k ->
  knows u (checks h k) g ->
  (existsb (fun j=>g (ray h k j)<?limit h k) (indices (S k))=true <-> routes h k u).
Proof.
  intros wf dep ok. destruct (see ok) as (_ & _ & rays).
  unfold routes. rewrite existsb_exists. apply some_iff. intro j.
  unfold indices. rewrite in_seq. destruct (le_dec j k) as [le|gt];[|intuition lia].
  rewrite rays,Nat.ltb_lt by assumption. unfold ray.
  assert (price:val (line h k j 0) u<limit h k)
    by (pose proof (@DepthSmall.bases h k u wf j le);lia).
  rewrite (@ray_test h k j u _ price). intuition lia.
Qed.

Theorem correct h k : 0<h ->
  works h k (budget h k) (checks h k) (fun rs=>decide h k (lookup (checks h k) rs)).
Proof.
  intros pos u wf dep. pose proof (@replay (checks h k) u) as known.
  unfold decide. rewrite !andb_true_iff,(@pairs h k u _ pos dep known),orb_true_iff,
    (@reuse h k u _ pos (proj1 (see known))),(@route h k u _ wf dep known),
    (@DepthSmall.boundary h k u wf dep),known,Nat.eqb_eq by now left.
  tauto.
Qed.

Theorem shape h k : 0<h ->
  length (checks h k)<=amount h k+3 /\
  WinnerHeight.bounded (limit h k) (checks h k).
Proof.
  intro pos. split.
  - pose proof (TriplePack.count (@all_fit h k pos)) as len.
    unfold checks,plain_rows. cbn [length]. rewrite !length_app,!length_map.
    unfold indices in *. rewrite !length_seq in *. rewrite MarkerCount.count in len.
    unfold MarkerSplit.charge. cbn [length]. rewrite ?length_app,?length_map,?length_seq. lia.
  - constructor;[constructor|]. unfold WinnerHeight.bounded. rewrite !Forall_app. split.
    + unfold plain_rows. constructor.
      * rewrite GuardLimit.point_eq. apply repeat_ok;lia.
      * apply Forall_app. split;apply Forall_forall;intros x mem;
          apply in_map_iff in mem as [t [<- _]];unfold GuardCover.readout,GuardFocus.probe;
          rewrite app_nil_r;apply JointDeepRows.focus_ok;lia.
    + split;apply Forall_forall;intros x mem;apply in_map_iff in mem as [t [<- _]].
      * apply DeepSide.high_ok.
      * apply line_ok;lia.
Qed.

Theorem optimal h k n H : 0<h -> 0<k ->
  (fixed h k (budget h k) n H <-> amount h k+3<=n /\ limit h k<=H).
Proof.
  intros pos side.
  assert (cap:SignalCap.cap h k (budget h k)=limit h k).
  { unfold SignalCap.cap. destruct (Nat.eqb_spec h 0),(Nat.eqb_spec (h+k) 1);auto;lia. }
  split.
  - intros (qs & f & <- & small & ok). split.
    + exact (@DeepLower.lower h k _ qs f pos side (Nat.lt_succ_diag_r _) ok).
    + rewrite <-cap. apply (proj1 (SignalExact.optimum h k (budget h k) H)). now exists qs,f.
  - intros [count height]. destruct (@shape h k pos) as [len low].
    set (qs:=checks h k) in *. set (f:=fun rs=>decide h k (lookup qs rs)).
    exists (qs++repeat [] (n-length qs)),(fun rs=>f (firstn (length qs) rs)).
    split;[rewrite length_app,repeat_length;lia|]. split.
    + apply Forall_app. split;[exact (WinnerHeight.monotone height low)|].
      generalize (n-length qs) as m. intro m. induction m;[constructor|].
      constructor;[constructor|assumption].
    + intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
        (length (map (fun x=>val x u) qs)) by apply length_map.
      rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
      exact (@correct h k pos u wf dep).
Qed.

Theorem exact h k n H : 0<h -> 0<k ->
  ((exists qs (f:list nat->bool),length qs=n /\ WinnerHeight.bounded H qs /\
    forall u,vlevel_wf (width h k) u -> depth u=budget h k ->
      (f (answer qs u)=true <-> total h k u)) <-> amount h k+3<=n /\ limit h k<=H).
Proof.
  intros pos side. rewrite <-(@optimal h k n H pos side).
  split;intros (qs & f & len & sm & ok);exists qs,f;
    split;[exact len| |exact len|];split;[exact sm| |exact sm|];intros u wf dep.
  - specialize (ok (DepthFloor.pad (budget h k) u) (DepthFloor.pad_scoped _ wf) (DepthFloor.pad_depth dep)).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total h k (budget h k) u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Print Assumptions see.
Print Assumptions some_iff.
Print Assumptions pairs.
Print Assumptions route.
Print Assumptions correct.
Print Assumptions shape.
Print Assumptions optimal.
Print Assumptions exact.
