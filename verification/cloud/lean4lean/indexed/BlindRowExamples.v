(** An escape above the origin frontier changes which test matters.
    Two unary rows, both with imax-free output. *)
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
From Stdlib Require Import NArith.
From Joint Require Import BlindRow BlindRowBlock BlindRowLedger BlindRowSelector.

Definition next_name := NameNum nameF 1%N.
Definition box : list entry := [(nameF,VLSucc a); (next_name,a)].
Definition arities : width := fun _ => 0.
Definition source (stuck:bool) : ranks := fun n =>
  if name_eqb n nameF then if stuck then VLIMax (VLSucc a) a else a
  else VLSucc (VLSucc VLZero).
Definition notes stuck := map (read (source stuck) arities) box.

Lemma scope stuck : valid (source stuck) arities box.
Proof.
  split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros n v [eq|[eq|[]]];injection eq as <- <-;destruct stuck;cbn;auto.
Qed.

Lemma shape : regular arities box.
Proof. apply (proj1 (regular_iff (scope false))). reflexivity. Qed.

Example probes stuck :
  end_at (notes stuck) = 1 /\
  sweep_at (notes stuck) false true = true /\
  sweep_at (notes stuck) true true = false /\
  sweep_at (notes stuck) true false = negb stuck /\
  charge None (notes stuck) = 12 /\
  charge (Some 2) (notes stuck) = 11.
Proof. destruct stuck;repeat split;reflexivity. Qed.

Example different stuck :
  (collapsed (world (source stuck) arities box) <-> stuck = false).
Proof.
  rewrite (BlindRowBlock.total (scope stuck) shape).
  destruct stuck;cbn;intuition discriminate.
Qed.

Example finite stuck k :
  at_number (world (source stuck) arities box) k <-> k <= 1 \/ stuck = false.
Proof.
  rewrite (AxisPrefixSpectrum.rank (scope stuck) shape),
    <- (run_test (scope stuck) shape).
  destruct stuck;cbn;intuition discriminate.
Qed.

Print Assumptions scope.
Print Assumptions shape.
Print Assumptions probes.
Print Assumptions different.
Print Assumptions finite.
