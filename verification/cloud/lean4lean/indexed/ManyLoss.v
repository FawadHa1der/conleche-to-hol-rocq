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
Local Unset Lia Cache.
From Joint Require Import SignalRoute FlatList.
From Joint Require SignalRouteGame PeakEdit PeakPack PeakRepair PeakBatch PeakCount PeakMachine
  FilterHit DeepLower DeepPoint DepthFloor OutsideLow.
From Joint Require OutsideHigh FilterBudget FilterCount DepthTotal.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation short := FilterBudget.short.

From Joint Require PairForce PairForceCount TripleRow TripleShape SidePack SideWeight.
From Joint Require Import ManyWorld.
From Joint Require ManyTags.
From Joint Require Import ManyRaw ManyTail ManySep.
From Joint Require ManyAllowed.
Section Fixed.
Variables (k j l:nat).
Hypotheses (jl:j<k) (ll:l<k) (ne:j<>l).
Local Abbreviation d := (width 1 k).
Local Abbreviation b := (bcut 1 k).
Local Abbreviation c := (ccut 1 k).
Local Abbreviation ref := (PeakEdit.ref 1 k).
Local Abbreviation cut := (PeakEdit.change 1 k).
Local Abbreviation paint := (coat k j l).
Variable x:list nat.
Local Abbreviation M := (nth 0 x 0).
Local Abbreviation Y := (nth (1+j) x 0).
Local Abbreviation Z := (nth (1+l) x 0).
Local Abbreviation T := (nth (1+k) x 0).
Local Abbreviation raw u := (val x (core k j u)).
Local Abbreviation R := (raw ref).
Local Abbreviation G := (val x (other (1+k) (1+j))).
Local Abbreviation B := (val x (ManyWorld.base k j l)).
Local Abbreviation sep := (SidePack.separates x).
Local Abbreviation loss := (SideWeight.evicts (ManyWorld.base k j l) x).

Local Abbreviation f := (floors k l x b c c).
Local Abbreviation U := (raw (cut (mark k l))).
Local Abbreviation V := (raw (cut (low k l false))).
Local Abbreviation W := (raw (cut (low k l true))).
Local Abbreviation a := (origin k j l).
Local Abbreviation e := (ManyWorld.price k j l).
Local Abbreviation w := (west k j l).
Local Abbreviation r := (east k j l).

Local Abbreviation charge := (SideWeight.losses (ManyWorld.base k j l) x (pairs k j l)).
Local Abbreviation n := (ManyTail.count k j l x).
Lemma bill : charge=fee (loss a)+(fee (loss e)+(fee (loss w)+(fee (loss r)+n))).
Proof.
  unfold SideWeight.losses. change (pairs k j l) with (a::e::w::r::tail k j l).
  now rewrite !cons_count,loss_count.
Qed.

Lemma raise : U=R -> 0<Nat.max R f -> loss a=false.
Proof.
  intros same pos. apply stays. unfold origin,high,ManyWorld.base. cbn [fst snd].
  rewrite GuardRaise.unchanged;rewrite !value,same;auto.
Qed.

Lemma marker : U=R -> M=0 \/ c<=R -> loss e=false.
Proof.
  intros same enough. apply stays. unfold ManyWorld.price,high,ManyWorld.base.
  cbn [fst snd]. rewrite !value,same. split;[reflexivity|].
  destruct enough as [off|ge];[unfold floors;now rewrite off|].
  apply (@tall k j l jl ll ne);lia.
Qed.

Lemma lower_w : V=R -> (M=0 /\ Z=0) \/ c<=R -> loss w=false.
Proof.
  intros same enough. apply stays. unfold west,ManyWorld.base.
  cbn [fst snd]. rewrite !value,same.
  destruct enough as [[m z]|ge];[unfold floors;now rewrite m,z|].
  split;apply (@tall k j l jl ll ne);lia.
Qed.

Lemma lower_r : W=R -> (M=0 /\ Z=0) \/ c<=R -> loss r=false.
Proof.
  intros same enough. apply stays. unfold east,ManyWorld.base.
  cbn [fst snd]. rewrite !value,same.
  destruct enough as [[m z]|ge];[unfold floors;now rewrite m,z|].
  split;apply (@tall k j l jl ll ne);lia.
Qed.

Lemma safe : 0<Y -> charge=0.
Proof.
  intro live. assert (ge:c<R) by exact (@free_price k j l jl ll ne x live).
  assert (eq:forall t,In t (short 1 k j) -> raw (cut t)=R)
    by (intros t hit;exact (@ManyRaw.free k j l jl ll ne x t hit live)).
  pose proof (eq _ (@ManyTags.mark_in k j l jl ll ne)) as u.
  pose proof (eq _ (@ManyTags.low_in k j l false jl ll ne)) as v.
  pose proof (eq _ (@ManyTags.low_in k j l true jl ll ne)) as y.
  rewrite bill,(raise u ltac:(lia)),(marker u ltac:(lia)),(lower_w v ltac:(lia)),
    (lower_r y ltac:(lia)),(@away k j l jl ll ne x live). reflexivity.
Qed.

Lemma inert : ManyAllowed.allowed k x -> Z=0 -> charge<=1.
Proof.
  intros ok off. pose proof (@clear k j l jl ll ne x (or_intror off)) as u.
  assert (eq:forall q,raw (cut (low k l q))=R).
  { intro q. destruct (Nat.eq_dec (raw (cut (low k l q))) R) as [same|diff];[assumption|].
    pose proof (proj1 (@light k j l ll x q diff)). lia. }
  assert (ok':(M=0 /\ Z=0) \/ c<=R).
  { destruct (Nat.eq_dec M 0) as [m|pos];[auto|right].
    pose proof (@signal k j l jl ll ne x ltac:(lia)). unfold ManyAllowed.allowed in ok. lia. }
  rewrite bill,(marker u ltac:(lia)),(lower_w (eq false) ok'),(lower_r (eq true) ok').
  pose proof (@single k j l jl ll ne x).
  destruct (Nat.eq_dec R 0) as [zero|yes].
  - rewrite (@shield k j l jl ll ne x ltac:(lia)). destruct (loss a);cbn [fee];lia.
  - rewrite (raise u ltac:(lia)). cbn [fee]. lia.
Qed.

Lemma active : ManyAllowed.allowed k x -> 0<Z -> charge<=2.
Proof.
  intros ok on. pose proof (@outer_lower 1 k x l ll).
  assert (off:M=0) by (unfold ManyAllowed.allowed in ok;lia).
  pose proof (@clear k j l jl ll ne x (or_introl off)) as u.
  assert (paid:c<=f).
  { unfold floors. eapply Nat.le_trans;[|apply Nat.le_max_r].
    eapply Nat.le_trans;[|apply Nat.le_max_l]. unfold vlevel_imax_nat. destruct Z;lia. }
  rewrite bill,(raise u ltac:(lia)),(marker u (or_introl off)).
  destruct (le_dec R c) as [hidden|expensive].
  - rewrite (@shield k j l jl ll ne x ltac:(lia)).
    destruct (loss w),(loss r);cbn [fee];lia.
  - pose proof (@single k j l jl ll ne x).
    destruct (Nat.eq_dec V R) as [v|discount].
    + rewrite (lower_w v ltac:(lia)). destruct (loss r);cbn [fee];lia.
    + assert (same:W=R).
      { destruct (Nat.eq_dec W R) as [eq|diff];[assumption|].
        destruct (@light k j l ll x false discount),(@light k j l ll x true diff). lia. }
      rewrite (lower_r same ltac:(lia)). destruct (loss w);cbn [fee];lia.
Qed.
End Fixed.

Theorem joint k x : 2<=k -> ManyAllowed.allowed k x ->
  SideWeight.losses (ManyWorld.base k 0 1) x (pairs k 0 1)+
  SideWeight.losses (ManyWorld.base k 1 0) x (pairs k 1 0)<=2.
Proof.
  intros many ok. destruct (Nat.eq_dec (nth (1+0) x 0) 0) as [y|y],
    (Nat.eq_dec (nth (1+1) x 0) 0) as [z|z].
  - pose proof (@inert k 0 1 ltac:(lia) ltac:(lia) ltac:(lia) x ok z).
    pose proof (@inert k 1 0 ltac:(lia) ltac:(lia) ltac:(lia) x ok y). lia.
  - rewrite (@safe k 1 0 ltac:(lia) ltac:(lia) ltac:(lia) x ltac:(lia)),Nat.add_0_r.
    apply (@active k 0 1);auto;lia.
  - rewrite (@safe k 0 1 ltac:(lia) ltac:(lia) ltac:(lia) x ltac:(lia)),Nat.add_0_l.
    apply (@active k 1 0);auto;lia.
  - rewrite (@safe k 0 1 ltac:(lia) ltac:(lia) ltac:(lia) x ltac:(lia)),
      (@safe k 1 0 ltac:(lia) ltac:(lia) ltac:(lia) x ltac:(lia)). lia.
Qed.
Print Assumptions bill.
Print Assumptions raise.
Print Assumptions marker.
Print Assumptions lower_w.
Print Assumptions lower_r.
Print Assumptions safe.
Print Assumptions inert.
Print Assumptions active.
Print Assumptions joint.
