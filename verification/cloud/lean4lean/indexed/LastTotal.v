(** The final positive path must contain every winner observation,
    two different full-marker queries and a zero of the reference.
    This closes the total-collapse problem when k=0. *)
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

From Joint Require PeakMachine PeakInterpolate PeakSpecial.

From Joint Require PeakStep PeakDecision.
From Joint Require PeakSplit PeakExact.
From Joint Require Import SignalRoute.

From Joint Require FilterCount.

From Joint Require FilterBudget.
Import SignalRouteFast.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation total := PeakMachine.total.

From Joint Require Import FilterHit.

From Joint Require FilterLight FilterHeavy FilterTotal LastPath.
Local Abbreviation ref := MarkerWorld.base.
Local Abbreviation edit := MarkerModel.variant.
Local Abbreviation list_all := MarkerCount.tickets.

From Joint Require Import LastPrice.

From Joint Require LastSignal.

From Joint Require Import LastReserve.


Definition ordinary h k x :=
  (0 <? val x (ref h k)) &&
  (if list_eq_dec Bool.bool_dec (code h x) (repeat true h) then false else true).

Lemma count_rows h k qs : 0<h ->
  (forall t,In t (list_all h k) -> exists x,In x qs /\ sees h k t x) ->
  forall x y z,In x qs -> In y qs -> In z qs ->
  full h x -> full h y -> x<>y -> val z (ref h k)=0 ->
  amount h k+3<=length qs.
Proof.
  intros pos all x y z mx my mz fx fy ne off.
  set (plain:=ordinary h k).
  assert (room:length (list_all h k)<=length (filter plain qs)).
  { apply MarkerModel.pack_both.
    - intros w i v j r. exact (@MarkerRepair.separate h k w i v j r).
    - intros t mem. destruct (all t mem) as (a & ma & test).
      exists a. split;[|assumption]. apply filter_In. split;[assumption|].
      unfold plain,ordinary. apply andb_true_iff. split.
      + apply Nat.ltb_lt. pose proof (MarkerModel.below h k t a). unfold sees in test. lia.
      + pose proof (GuardDrop.missing mem test).
        destruct (list_eq_dec Bool.bool_dec (code h a) (repeat true h));[contradiction|reflexivity]. }
  assert (live:forall a, full h a -> 0<val a (ref h k)).
  { intros a on. pose proof (proj1 (GuardLimit.full _ _) on 0 pos) as one.
    pose proof (@peak_lower h a 0 pos). pose proof (GuardDrop.covers h a).
    unfold ref. cbn [vlevel_eval]. lia. }
  assert (dark:forall a,full h a -> plain a=false).
  { intros a on. unfold plain,ordinary,full in *.
    destruct (list_eq_dec Bool.bool_dec (code h a) (repeat true h));[now rewrite andb_false_r|contradiction]. }
  assert (more:length [x;y;z]<=length (filter (fun a=>negb (plain a)) qs)).
  { apply NoDup_incl_length.
    - pose proof (live x fx). pose proof (live y fy).
      assert (xz:x<>z) by (intro eq;subst;lia).
      assert (yz:y<>z) by (intro eq;subst;lia).
      constructor;[cbn;intuition congruence|]. constructor;[cbn;intuition congruence|].
      constructor;[cbn;tauto|constructor].
    - intros a mem. apply filter_In. rewrite negb_true_iff.
      destruct mem as [<-|[<-|[<-|[]]]];split;auto. unfold plain,ordinary. now rewrite off. }
  assert (length (filter plain qs)+length (filter (fun a=>negb (plain a)) qs)=length qs).
  { clear -plain. induction qs as [|a qs ih];[reflexivity|]. cbn [filter].
    destruct (plain a);cbn [negb length];lia. }
  rewrite MarkerCount.count in room. cbn [length] in more. unfold amount. lia.
Qed.

Lemma nonempty h k : 0<h -> 1<h+k -> list_all h k<>[].
Proof.
  intros pos many empty. assert (nz:0<amount h k).
  { destruct (Nat.eq_dec k 0) as [->|out].
    - unfold amount. assert (2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
      assert (h<=h*2^(h-1)-h) by nia. lia.
    - pose proof (@FilterLight.budget h k pos ltac:(lia)). lia. }
  unfold amount in nz. rewrite <-MarkerCount.count,empty in nz. cbn in nz. lia.
Qed.

Theorem necessary h k n (a:machine n) :
  0<h -> 1<h+k -> PeakLower.solves h k (total h k) a -> amount h k+3<=n.
Proof.
  intros pos many ok.
  destruct (@LastReserve.limit h k n a (list_all h k)) as (C & big & small).
  destruct (@LastSignal.negative h k C pos) as [wf no].
  assert (miss:run a (lift h C (ref h k))<>true) by (intro hit;apply no;now apply (ok _ wf)).
  assert (yes:forall t,In t (list_all h k) -> run a (level h k t C)=true).
  { intros t mem. apply (ok _ (@LastPrice.wf h k t C mem)).
    exact (@LastSignal.positive h k t C pos big mem). }
  destruct (@LastPath.last tag (list_all h k) n a (lift h C (ref h k))
    (fun t=>level h k t C) (@nonempty h k pos many)
    ltac:(intros t m;cbv beta;rewrite (yes t m);assumption)) as (t & mem & all).
  destruct (@stop_signal h k n a t C ok mem (yes t mem)) as (y & my & fy & hi).
  destruct (@opening h k n a t C (ex_intro _ y (conj my fy))) as (x & mx & fx & seen).
  destruct (@start_zero h k n a t C pos ok mem (yes t mem)) as (z & mz & off).
  pose proof (small t mem x seen).
  rewrite <-(HiddenCount.size a (level h k t C)).
  refine (@count_rows h k _ pos _ x y z mx my mz fx fy ltac:(intro e;subst;lia) off).
  intros i mi. destruct (all i mi) as (r & mr & neq).
  exists r. split;[assumption|]. intro same. apply neq.
  unfold level,lift. cbn [vlevel_eval]. now rewrite same.
Qed.

Theorem bounds h k : 0<h -> 1<h+k ->
  (forall n (a:machine n),PeakLower.solves h k (total h k) a -> amount h k+3<=n) /\
  exists a:machine (amount h k+k+3),PeakLower.solves h k (total h k) a.
Proof.
  intros pos many. split;[intros n a;now apply necessary|now apply FilterTotal.upper].
Qed.

Theorem exact h n : 1<h ->
  ((exists a:machine n,PeakLower.solves h 0 (total h 0) a) <-> amount h 0+3<=n).
Proof.
  intro many. split.
  - intros [a ok]. exact (@necessary h 0 n a ltac:(lia) ltac:(lia) ok).
  - intro le. destruct (@FilterTotal.upper h 0 ltac:(lia)) as [a ok].
    destruct (@FilterLight.widen n _ a ltac:(unfold FilterTotal.cost;lia)) as [b eq].
    exists b. intros u wf. rewrite eq. now apply ok.
Qed.

Print Assumptions count_rows.
Print Assumptions nonempty.
Print Assumptions necessary.
Print Assumptions bounds.
Print Assumptions exact.
