(** The separating query occurs on both runs of the adaptive
    decision tree. The bound survives a promise of all numerical
    ranks, and holds even for a fixed list with arbitrary readout. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum SupportWeight WinnerErase WinnerFocus WindowCount WindowGuard
  WindowWorld BlindRowMachine MarkerWorld PeakCuts HiddenModel HiddenCount.
From Joint Require SignalRoute PeakSpectrum GuardSignal GuardLimit PeakStatic
  PeakMachine RidgeGate DepthSmall DepthTotal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation numbers := PeakMachine.numbers.
Local Abbreviation escape := PeakStatic.escape.
Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import HeightPair.

Lemma common n (a:machine n) u v : run a u<>run a v ->
  exists xs, In xs (transcript a u) /\ In xs (transcript a v) /\ val xs u<>val xs v.
Proof.
  induction a as [b|n xs next ih];[cbn;tauto|].
  cbn [run transcript]. destruct (Nat.eq_dec (val xs u) (val xs v)) as [eq|diff].
  - rewrite eq. intro ne. destruct (ih _ ne) as (ys & x & y & z).
    exists ys. now split;[right|split;[right|]].
  - intro. exists xs. now split;[left|split;[left|]].
Qed.

Theorem strong h k D n (a:machine n) : 0<h -> 1<h+k ->
  (forall u,vlevel_wf (width h k) u -> depth u=D -> numbers h k u ->
    (run a u=true <-> total h k u)) ->
  exists xs, In xs (transcript a (free h k D)) /\ In xs (transcript a (charged h k D)) /\
    separates h k D xs /\ S (S D)<=nth (h+k) xs 0.
Proof.
  intros pos two ok. destruct (scoped h k D) as [wf wg].
  destruct (depths h k D) as [df dg]. destruct (@ranks h k D pos two) as [nf ng].
  destruct (@different h k D pos two) as [yes no].
  assert (ne:run a (free h k D)<>run a (charged h k D)).
  { intro eq. apply no,(ok _ wg dg ng). rewrite <-eq. now apply (ok _ wf df nf). }
  destruct (common ne) as (xs & m & n' & diff). apply region in diff.
  exists xs. split;[assumption|]. split;[assumption|]. split;[assumption|].
  exact (necessary pos diff).
Qed.

Theorem exact h k D n (a:machine n) : 0<h -> 1<h+k ->
  (forall u,vlevel_wf (width h k) u -> depth u=D -> (run a u=true <-> total h k u)) ->
  exists xs, In xs (transcript a (free h k D)) /\ In xs (transcript a (charged h k D)) /\
    S (S D)<=nth (h+k) xs 0.
Proof.
  intros pos two ok. destruct (@strong h k D n a pos two (fun u wf d _=>ok u wf d))
    as (xs & m & m' & _ & big). exists xs. auto.
Qed.

Theorem adaptive h k D n (a:machine n) : 0<h -> 1<h+k -> DepthTotal.bounded h k D a ->
  exists xs, In xs (transcript a (free h k D)) /\ In xs (transcript a (charged h k D)) /\
    S (S D)<=nth (h+k) xs 0.
Proof.
  intros pos two ok. apply exact;[assumption|assumption|].
  intros u wf dep. apply ok;[assumption|lia].
Qed.

Lemma member qs u v : answer qs u<>answer qs v -> exists xs,In xs qs /\ val xs u<>val xs v.
Proof.
  induction qs as [|x qs ih];[cbn;tauto|].
  destruct (Nat.eq_dec (val x u) (val x v)) as [eq|diff].
  - unfold answer in *. cbn [map]. rewrite eq. intro ne.
    destruct (ih ltac:(congruence)) as [ys [mem test]]. exists ys. now split;[right|].
  - intro. exists x. now split;[left|].
Qed.

Theorem fixed h k D qs (read:list nat->Prop) : 0<h -> 1<h+k ->
  (forall u,vlevel_wf (width h k) u -> depth u=D -> numbers h k u ->
    (read (answer qs u) <-> total h k u)) ->
  exists xs,In xs qs /\ separates h k D xs /\ S (S D)<=nth (h+k) xs 0.
Proof.
  intros pos two ok. destruct (scoped h k D) as [wf wg].
  destruct (depths h k D) as [df dg]. destruct (@ranks h k D pos two) as [nf ng].
  destruct (@different h k D pos two) as [yes no].
  assert (ne:answer qs (free h k D)<>answer qs (charged h k D)).
  { intro eq. apply no,(ok _ wg dg ng). rewrite <-eq. now apply (ok _ wf df nf). }
  destruct (member ne) as (xs & mem & diff). apply region in diff.
  exists xs. split;[assumption|]. split;[assumption|exact (necessary pos diff)].
Qed.

Print Assumptions common.
Print Assumptions strong.
Print Assumptions exact.
Print Assumptions adaptive.
Print Assumptions member.
Print Assumptions fixed.
