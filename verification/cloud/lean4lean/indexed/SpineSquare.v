(** Both limits on summary replacement occur after genuine admission.
    One copy can typecheck while two copies fail. Even beyond the
    square, checked equality sees the alpha shortcut which is not part
    of an inference summary. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.
From Joint Require Import SpineAdmit.
From Stdlib Require Import NArith.
From Joint Require Import SpineCompact.
From Joint Require SpineEqual.

Definition x:=leaf 0.
Definition n:=NameNum NameAnon 79%N.
Definition mode:=definition HintOpaque.
Definition input t a:=BottomAdmit.input n mode t (arr x a).
Definition table t a:=BottomAdmit.add [] n mode t (arr x a).

Lemma installed t a :
  DLeafDecide.synth bit [] t=Some (DLeafSimple.classify bit (arr x a)) ->
  admit (BottomAdmit.cost mode t (arr x a)) [] (input t a)=Accept (table t a) /\
  certifiable (table t a).
Proof.
  intro ty. unfold input,table. split.
  - apply BottomEntry.accepted. split;[reflexivity|]. split;[reflexivity|].
    split;[now right|]. split;[apply Nat.le_refl|reflexivity].
  - apply (proj2 (BottomHistory.histories PrefixMatchBridge.start n mode t (arr x a))).
    split;[reflexivity|now right].
Qed.

Lemma present t a d :
  Forall (found (table t a)) (copies [link n x a] d).
Proof.
  induction d as [|d ih];constructor;[|assumption].
  exists mode,(body t). reflexivity.
Qed.

Definition k:=Arrows.lam x (Arrows.lam x (var 0)).
Definition shift:=link n x (arr x x).
Definition g:=ctx [x].

Theorem sharp d :
  let env:=table k (arr x x) in
  admit 2 [] (input k (arr x x))=Accept env /\ certifiable env /\
  infer 6 env [] g (term (copies [shift] 1) (var 0))=Accept (paint (arr x x)) /\
  infer 6 env [] g (term (copies [shift] (2+d)) (var 0))=Reject TypeMismatch.
Proof.
  cbv zeta. destruct (@installed k (arr x x) eq_refl) as [ok cert].
  split;[exact ok|]. split;[exact cert|].
  unfold g,shift. rewrite (@SpineInfer.inference _ _ [x] (var 0) 6 (present k (arr x x) 1)),
    (@SpineInfer.inference _ _ [x] (var 0) 6 (present k (arr x x) (2+d))).
  rewrite !packed,square. split;reflexivity.
Qed.

Definition id:=Arrows.lam x (var 0).
Definition loops d:=copies [link n x x] d.

Theorem equality_limit :
  let env:=table id x in
  let a:=term (loops 2) (var 0) in
  let b:=term (loops 3) (var 0) in
  admit 2 [] (input id x)=Accept env /\ certifiable env /\
  pack (loops 2)=pack (loops 3) /\
  infer 2 env [] g a=Accept (paint x) /\ infer 2 env [] g b=Accept (paint x) /\
  check_defeq 2 env [] g a a=Accept tt /\
  check_defeq 2 env [] g a b=Decline OutOfFuel /\
  check_defeq 3 env [] g a b=Accept tt.
Proof.
  cbv zeta. destruct (@installed id x eq_refl) as [ok cert].
  split;[exact ok|]. split;[exact cert|]. split;[reflexivity|].
  unfold g,loops. rewrite !SpineInfer.inference,!SpineEqual.public by apply present.
  repeat split.
Qed.

Print Assumptions installed.
Print Assumptions present.
Print Assumptions sharp.
Print Assumptions equality_limit.
