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

(** Two terms with a common bound C. A required positive coordinate
    resets both branches to zero if it is absent. A required zero
    coordinate pushes both branches to the common upper envelope
    if it is present. Either mismatch erases the initial difference. *)
Fixpoint latch (w:word) C (raised:bool) :=
  match w with
  | []=>if raised then strat_numeral C else VLZero
  | a::s=>let x:=VLParam (length s) in let u:=latch s C raised in
    if a then VLIMax u x else VLMax u (VLIMax (strat_numeral C) x)
  end.

Lemma scoped w C raised d : length w<=d -> vlevel_wf d (latch w C raised).
Proof.
  induction w as [|[|] w ih];cbn [length latch vlevel_wf];intro le.
  - destruct raised;[exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _))|exact I].
  - split;[apply ih;lia|lia].
  - split;[apply ih;lia|]. split;[exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _))|lia].
Qed.
Lemma bound w C raised : depth (latch w C raised)<=C.
Proof.
  induction w as [|[|] w ih];cbn [latch depth].
  - destruct raised;[rewrite numeral|cbn];lia.
  - lia.
  - rewrite numeral. lia.
Qed.

Lemma read w C xs :
  let p:=val xs (peak (length w)) in
  let lo:=val xs (latch w C false) in let hi:=val xs (latch w C true) in
  lo<=Nat.max p C /\ hi<=Nat.max p C /\
  (code (length w) xs=w -> lo=p /\ hi=Nat.max p C) /\
  (code (length w) xs<>w -> lo=hi).
Proof.
  induction w as [|[|] w ih].
  { cbn [length latch peak vlevel_eval]. rewrite strat_numeral_eval. intuition lia. }
  all:cbv zeta in *;cbn [length latch peak vlevel_eval code];unfold vlevel_imax_nat;
    rewrite ?strat_numeral_eval;
    destruct (list_eq_dec Bool.bool_dec (code (length w) xs) w) as [eq|ne];
    [rewrite eq|];destruct (nth (length w) xs 0);cbn [Nat.ltb Nat.leb];
    destruct ih as (a & b & c & e);try specialize (e ne);try specialize (c eq);
    repeat split;intros;try lia;try congruence.
Qed.

Print Assumptions scoped.
Print Assumptions bound.
Print Assumptions read.
