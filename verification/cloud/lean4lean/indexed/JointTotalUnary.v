(** Unary recognition and collapse share a third output sample.
    When the unit value rises, a live axis is already guaranteed. *)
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
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.
From Joint Require Import BothTotal BothTotalLower BothTotalExact.
From Joint Require Import UnaryTest JointTotal.

Definition step c a := if a <=? c then S c else Nat.min 2 (S c).
Definition decide c a r := if a <=? c then c <? r
  else if c =? 0 then a =? 1 else (a =? S c) && (a <? r).

Definition unary :=
  ask_input [1] (fun x =>
    ask_output [] (fun c =>
      ask_output [1] (fun a =>
        ask_output [step c a] (fun r => return_bool ((x =? 0) && decide c a r))))).

Lemma output v : vlevel_wf 1 v ->
  let c := val [] v in let a := val [1] v in
  (decide c a (val [step c a] v) = true <-> peaks 1 v /\ live v 0 = true).
Proof.
  intro wf. cbv zeta. rewrite <- (detect wf),(UnaryTest.exact wf).
  unfold decide,step,UnaryTest.test.
  destruct (Nat.leb_spec (val [1] v) (val [] v)) as [flat|rise].
  - rewrite Nat.ltb_lt. destruct (live v 0) eqn:l.
    + pose proof (@dominates v 0 l [S (val [] v)]) as big. cbn [nth] in big. intuition lia.
    + pose proof (@stationary v 0 l (S (val [] v))) as e.
      change (val [S (val [] v)] v = val [] v) in e. intuition lia.
  - assert (l : live v 0 = true).
    { destruct (live v 0) eqn:l;[reflexivity|].
      pose proof (@stationary v 0 l 1) as e. change (val [1] v = val [] v) in e. lia. }
    rewrite l. cbn [orb]. destruct (Nat.eqb_spec (val [] v) 0) as [z|nz].
    + rewrite z,andb_true_iff,!Nat.eqb_eq,Nat.ltb_lt.
      pose proof (@dominates v 0 l [2]) as le. cbn [nth] in le. intuition lia.
    + replace (Nat.min 2 (S (val [] v))) with 2 by lia. tauto.
Qed.

Theorem upper : solves 0 unary.
Proof.
  intros u v wu wv. unfold unary. cbn [result]. rewrite andb_true_iff,Nat.eqb_eq,(output wv).
  split.
  - intros [z [p live]]. split;[exact p|]. apply (proj2 (@witness 0 _ _ wu wv p)).
    exists 0. split;[lia|]. exact (conj z live).
  - intros [p hit]. destruct (proj1 (@witness 0 _ _ wu wv p) hit) as (i & lt & z & l).
    replace i with 0 in * by lia. exact (conj z (conj p l)).
Qed.

Lemma height H : (forall c, S c <= H c) -> safe 0 unary H.
Proof.
  intros ge u v wu wv. specialize (ge (val [] v)).
  unfold unary. cbn [within]. repeat split;intros [|[|i]];cbn [nth];try lia.
  unfold step. destruct (_ <=? _);lia.
Qed.

Definition x := VLParam 0.
Definition base := VLSucc x.
Definition two := VLSucc (VLSucc VLZero).
Definition other i :=
  match i with
  | 0 => VLIMax base x
  | 1 => VLMax base (VLIMax (VLSucc two) x)
  | _ => VLMax (VLSucc VLZero) (VLIMax two x)
  end.

Lemma bad i : vlevel_wf 1 (other i) /\ recognize 1 (other i) = false.
Proof. destruct i as [|[|i]];repeat split;cbn;lia. Qed.

Lemma region i xs : i < 3 -> val xs (other i) <> val xs base ->
  Nat.min (nth 0 xs 0) 2 = i.
Proof.
  destruct i as [|[|i]];unfold other,base,x,two;cbn [vlevel_eval];
    unfold vlevel_imax_nat;destruct (nth 0 xs 0) as [|[|j]];cbn beta iota zeta;intros;lia.
Qed.

Theorem lower n (t:strategy n) : solves 0 t -> 4 <= n.
Proof.
  intro ok. assert (wf : vlevel_wf 1 base) by (cbn;lia).
  assert (p : peaks 1 base) by (apply (@peak 1 base wf);reflexivity).
  assert (all : forall i, i < 1 -> live base i = true).
  { intros i lt. replace i with 0 by lia. reflexivity. }
  destruct (@last 0 n t ok base wf p all) as (u & wu & hit & pay).
  assert (bound : spent t u base + 3 <= n).
  { refine (@count n t u base other 3 _ _).
    - intros i j xs a b m n0. exact (eq_trans (eq_sym (@region i xs a m)) (@region j xs b n0)).
    - intros i lt. destruct (bad i) as [w no]. rewrite hit,(ok _ _ wu w).
      intros [good _]. pose proof (proj2 (detect w) good). congruence. }
  lia.
Qed.

Lemma height_lower n (t:strategy n) H :
  solves 0 t -> safe 0 t H -> forall c, S c <= H c.
Proof.
  intros ok cap. apply (@BothTotalExact.height_lower 0 n t H).
  - intros u v wu wv p. rewrite (ok _ _ wu wv). tauto.
  - intros u v wu wv p. exact (cap _ _ wu wv).
Qed.

Print Assumptions output.
Print Assumptions upper.
Print Assumptions height.
Print Assumptions bad.
Print Assumptions region.
Print Assumptions lower.
Print Assumptions height_lower.
