(** The two boards decide exactly when imax can be eliminated. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow.
From Joint Require Import AxisPrefixOrigin.
From Joint Require Import AxisPrefixSpectrum.
From Joint Require Import AxisPrefixExamples.
From Joint Require Import AxisPrefixDetect.

Fixpoint simple v :=
  match v with
  | VLZero | VLParam _ => true
  | VLSucc a => simple a
  | VLMax a b => simple a && simple b
  | VLIMax _ _ => false
  end.

Fixpoint shift i t :=
  match t with 0 => VLParam i | S k => VLSucc (shift i k) end.

Fixpoint rebuild v is_ :=
  match is_ with
  | [] => strat_numeral (val [] v)
  | i::rest =>
    if live v i then VLMax (shift i (offset v i)) (rebuild v rest)
    else rebuild v rest
  end.

Lemma shift_spec U i t : i < U ->
  vlevel_wf U (shift i t) /\ simple (shift i t) = true /\
  forall xs, val xs (shift i t) = nth i xs 0 + t.
Proof.
  intro lt. induction t as [|t [a [c e]]];cbn [shift simple vlevel_wf vlevel_eval].
  - repeat split;try lia.
  - split;[assumption|]. split;[assumption|]. intro xs. rewrite e. lia.
Qed.

Lemma rebuild_spec U v is_ : (forall i, In i is_ -> i < U) ->
  vlevel_wf U (rebuild v is_) /\ simple (rebuild v is_) = true.
Proof.
  induction is_ as [|i rest ih];intro sub;cbn [rebuild].
  - split.
    + exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _)).
    + induction (val [] v);cbn;auto.
  - specialize (ih ltac:(intros j m;apply sub;now right)).
    destruct (live v i);[|assumption].
    destruct (@shift_spec U i (offset v i) (sub i (or_introl eq_refl))) as [a [c _]].
    cbn [vlevel_wf simple]. now rewrite c,(proj2 ih).
Qed.

Lemma envelope U v is_ xs : vlevel_wf U v -> (forall i, In i is_ -> i < U) ->
  let z := val xs (rebuild v is_) in
  val [] v <= z /\ z <= val xs v /\
  forall i, In i is_ -> live v i = true -> nth i xs 0 + offset v i <= z.
Proof.
  intros wf. induction is_ as [|i rest ih];intro sub;cbn [rebuild].
  - rewrite strat_numeral_eval. split;[lia|]. split.
    + apply (@mono U _ _ _ wf). intros [|i] _;apply Nat.le_0_l.
    + intros j bad. contradiction.
  - destruct (ih ltac:(intros j m;apply sub;now right)) as [a [b c]].
    destruct (live v i) eqn:p.
    + cbn [vlevel_eval].
      rewrite (proj2 (proj2 (@shift_spec U i (offset v i) (sub i (or_introl eq_refl))))).
      pose proof (@lower U v i wf p xs). split;[lia|]. split;[lia|].
      intros j [<-|m] q;[lia|specialize (c j m q);lia].
    + split;[assumption|]. split;[assumption|].
      intros j [<-|m] q;[congruence|exact (c j m q)].
Qed.

Theorem normal U v : vlevel_wf U v -> recognize U v = true ->
  vlevel_equiv v (rebuild v (seq 0 U)).
Proof.
  intros wf r xs.
  destruct (@envelope U v (seq 0 U) xs wf ltac:(intros i m;apply in_seq in m;lia))
    as [a [b c]].
  destruct (Nat.lt_ge_cases (val [] v) (val xs v)) as [gt|le];[|lia].
  pose proof (proj1 (@detect U v wf) r) as p.
  destruct (@p xs gt) as (i & t & lt & z & e & low).
  destruct (@largest v i t low) as [yes cap].
  specialize (c i ltac:(apply in_seq;lia) yes). lia.
Qed.

Theorem eliminate U v : vlevel_wf U v ->
  (recognize U v = true <->
   exists w, vlevel_wf U w /\ simple w = true /\ vlevel_equiv v w).
Proof.
  intro wf. split.
  - intro r. exists (rebuild v (seq 0 U)).
    destruct (@rebuild_spec U v (seq 0 U) ltac:(intros i m;apply in_seq in m;lia)) as [a b].
    exact (conj a (conj b (@normal U v wf r))).
  - intros (w & ok & s & eq).
    assert (p : plain w = true).
    { clear -s. induction w;cbn [simple plain] in *;try discriminate;auto.
      rewrite andb_true_iff in *. intuition. }
    pose proof (@peak U w ok p) as m. apply (proj2 (@detect U v wf)).
    intros xs. rewrite (eq []),(eq xs). intro lt.
    destruct (@m xs lt) as (i & t & a & b & c & d).
    exists i,t. split;[assumption|]. split;[assumption|]. split;[assumption|].
    intro ys. rewrite (eq ys). apply d.
Qed.

Definition recognized (K:width) (rs:list entry) :=
  forallb (fun p => recognize (S (K (fst p))) (snd p)) rs.

Theorem recognized_exact J K rs : valid J K rs ->
  (recognized K rs = true <-> regular K rs).
Proof.
  intro ok. unfold recognized. rewrite forallb_forall. split.
  - intros y n v m. exact (proj1 (detect (proj2 (proj2 ok n v m))) (y (n,v) m)).
  - intros reg [n v] m. exact (proj2 (detect (proj2 (proj2 ok n v m))) (reg n v m)).
Qed.

Example tests :
  recognize 1 (VLIMax (strat_numeral 1) x) = true /\
  recognize 1 (VLIMax (strat_numeral 2) x) = false /\
  recognize 2 hidden = false /\
  fits 1 (VLIMax (strat_numeral 2) x) 0 = true /\
  fits 1 (VLMax (strat_numeral 1) (VLIMax (strat_numeral 2) x)) 1 = false /\
  fits 1 (VLMax (strat_numeral 1) (VLIMax (strat_numeral 2) x)) 2 = true.
Proof. repeat split;reflexivity. Qed.

Print Assumptions shift_spec.
Print Assumptions rebuild_spec.
Print Assumptions envelope.
Print Assumptions normal.
Print Assumptions eliminate.
Print Assumptions recognized_exact.
Print Assumptions tests.
