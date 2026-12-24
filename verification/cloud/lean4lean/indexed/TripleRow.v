(** The three ordinary winners of one outside coordinate.
    One support uses just the outside slot, the other also the signal. *)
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

From Joint Require FilterLight FilterHeavy FilterTotal LastTotal.
From Joint Require SideGame.


Definition mask h k j (b:bool) := code (width h k) (line h k j (if b then 1 else 0)).
Definition token h k j b i : tag := (true,(mask h k j b,i)).
Definition solo h k j := token h k j false (h+j).
Definition sidewin h k j := token h k j true (h+j).
Definition pulsewin h k j := token h k j true (h+k).
Definition row d (t:tag) := GuardFocus.probe (S (S d)) (fst (snd t)) (snd (snd t)).

Lemma places n j xs : j<n ->
  (forall i,i<n -> nth i xs 0=if i=?j then 1 else 0) ->
  positions (code n xs)=[j].
Proof.
  induction n as [|n ih];intros lt eq;[lia|]. cbn [code positions].
  rewrite code_length,eq by lia. destruct (Nat.eqb_spec n j) as [->|ne].
  - assert (empty:forall m,m<=j -> positions (code m xs)=[]).
    { induction m as [|m step];intro le;[reflexivity|]. cbn [code positions].
      rewrite eq by lia. destruct (Nat.eqb_spec m j);[lia|apply step;lia]. }
    cbn. now rewrite empty.
  - apply ih;[lia|intros;apply eq;lia].
Qed.

Lemma members h k j b : j<k ->
  positions (mask h k j b)=if b then [h+k;h+j] else [h+j].
Proof.
  intro lt. unfold mask,width. cbn [code positions]. rewrite code_length,endpt.
  assert (base:forall t,positions (code (h+k) (line h k j t))=[h+j]).
  { intro t. apply places;[lia|]. intros i small. rewrite side by assumption.
    destruct (Nat.eqb_spec i (h+k));[lia|reflexivity]. }
  destruct b;cbn [Nat.ltb Nat.leb];now rewrite base.
Qed.

Lemma listed h k j b i : 0<h -> j<k -> In i (positions (mask h k j b)) ->
  In (token h k j b i) (MarkerCount.tickets h k).
Proof.
  intros pos lt win. unfold token. apply MarkerCount.listed,WindowExactCount.listed.
  split;[apply code_length|]. split;[|assumption]. unfold window,mask,width.
  set (x:=line h k j (if b then 1 else 0)).
  destruct (WindowGuard.masks h k x) as [cut live]. rewrite cut, live.
  split.
  - intro all. pose proof (proj1 (GuardLimit.full _ _) all 0 pos) as bad.
    unfold x in bad. rewrite side in bad by assumption.
    destruct (Nat.eqb_spec 0 (h+j)),(Nat.eqb_spec 0 (h+k));lia.
  - pose proof (@outer_lower h k x j lt) as on. unfold x in on.
    rewrite side,Nat.eqb_refl in on by assumption. unfold x;lia.
Qed.

Lemma coord w i n r :
  nth r (focus w i n) 0 =
  if in_dec Nat.eq_dec r (positions w) then if r=?i then n else 1 else 0.
Proof.
  induction w as [|b w ih].
  - now destruct r.
  - cbn [focus]. destruct (lt_dec r (length w)) as [lt|ge].
    + rewrite app_nth1 by now rewrite WinnerFocus.width. rewrite ih.
      destruct (in_dec _ _ _), (in_dec _ _ _);try reflexivity;
        destruct b;cbn [positions In] in *;intuition lia.
    + rewrite app_nth2 by (rewrite WinnerFocus.width;lia). rewrite WinnerFocus.width.
      assert (miss:~In r (positions w)) by (intro m;pose proof (WinnerFocus.size m);lia).
      destruct (in_dec Nat.eq_dec r (positions (b::w))) as [hit|notin].
      * destruct b;cbn [positions In] in hit;[destruct hit as [<-|bad]|];try contradiction.
        now rewrite Nat.sub_diag.
      * destruct b;[assert (length w<>r) by (intro e;apply notin;now left)|].
        -- destruct (r-length w) as [|[|m]] eqn:e;[lia|reflexivity|reflexivity].
        -- now destruct (r-length w) as [|[|m]].
Qed.

Lemma at_slot h k j b i d r : j<k ->
  nth r (row d (token h k j b i)) 0=
  if in_dec Nat.eq_dec r (if b then [h+k;h+j] else [h+j])
  then if r=?i then (if b then d else S d) else 1 else 0.
Proof.
  intro lt. unfold row,GuardFocus.probe,token. cbn [fst snd].
  rewrite app_nil_r,coord,<-number,members by assumption.
  destruct b;cbn [length];replace (S (S d)-2) with d by lia; replace (S (S d)-1) with (S d) by lia;reflexivity.
Qed.

Print Assumptions members.
Print Assumptions listed.
Print Assumptions coord.
Print Assumptions at_slot.
