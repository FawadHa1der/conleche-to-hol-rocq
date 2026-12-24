(** A one-unit change detected only by the unique winning slot.
    Positions are numbered in valuation order. Bits are stored backwards. *)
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

Fixpoint other d i :=
  match d with
  | 0 => VLZero
  | S k => if k =? i then other k i else VLMax (other k i) (VLParam k)
  end.

Lemma scoped d i U : d <= U -> vlevel_wf U (other d i).
Proof.
  induction d as [|d ih];intro le;[exact I|]. cbn [other].
  destruct (d =? i);[apply ih;lia|split;[apply ih|];cbn;lia].
Qed.

Lemma bounds d i xs : val xs (other d i) <= val xs (peak d) /\
  (d <= i -> val xs (other d i) = val xs (peak d)) /\
  (val xs (other d i) < val xs (peak d) -> nth i xs 0 = val xs (peak d)).
Proof.
  induction d as [|d [le [out hit]]];[cbn;lia|]. cbn [other peak vlevel_eval].
  destruct (Nat.eqb_spec d i);cbn [vlevel_eval];[subst|];lia.
Qed.

Lemma included d i j xs : j < d -> j <> i -> nth j xs 0 <= val xs (other d i).
Proof.
  induction d as [|d ih];intros lt ne;[lia|]. cbn [other].
  destruct (Nat.eqb_spec d i);cbn [vlevel_eval].
  - apply ih;lia.
  - destruct (Nat.eq_dec j d);[subst|specialize (ih ltac:(lia))];lia.
Qed.

Lemma monotone d xs z :
  val xs z <= val xs (peak d) ->
  val xs (bump d z) <= val xs (SupportLadder.input d).
Proof.
  rewrite SupportLadder.price.
  assert (general : forall n p, val xs z <= p -> val xs (peak n) <= p ->
    val xs (bump n z) <= p + weight (code n xs)).
  { induction n as [|n ih];intros p le hi;[cbn;lia|].
    cbn [peak vlevel_eval] in hi. specialize (ih p le ltac:(lia)).
    cbn [code bump weight vlevel_eval]. unfold vlevel_imax_nat.
    destruct (nth n xs 0);cbn [Nat.ltb Nat.leb];lia. }
  intro le. now apply general.
Qed.

Lemma strictly d xs z :
  val xs z < val xs (peak d) ->
  val xs (bump d z) < val xs (SupportLadder.input d).
Proof.
  rewrite SupportLadder.price.
  assert (general : forall n p, val xs z < p -> val xs (peak n) <= p ->
    val xs (bump n z) < p + weight (code n xs)).
  { induction n as [|n ih];intros p le hi;[cbn;lia|].
    cbn [peak vlevel_eval] in hi. specialize (ih p le ltac:(lia)).
    cbn [code bump weight vlevel_eval]. unfold vlevel_imax_nat.
    destruct (nth n xs 0);cbn [Nat.ltb Nat.leb];lia. }
  intro le. now apply general.
Qed.

Lemma maximal d xs i :
  val xs (bump d (other d i)) < val xs (SupportLadder.input d) <->
  val xs (other d i) < val xs (peak d).
Proof.
  split;[|apply strictly]. pose proof (proj1 (bounds d i xs)).
  destruct (le_lt_dec (val xs (peak d)) (val xs (other d i)));[|auto].
  rewrite (grows l),SupportLadder.price. lia.
Qed.

Print Assumptions scoped.
Print Assumptions bounds.
Print Assumptions included.
Print Assumptions monotone.
Print Assumptions strictly.
Print Assumptions maximal.
