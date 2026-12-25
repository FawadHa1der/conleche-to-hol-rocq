(** A unary operation is measured on arbitrary pending operands.
    Its first descent determines the depth. After the first named
    call there are w-1 further calls before reaching the operand.
    Saturating subtraction handles every premature round cutoff. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Front Require Import HeadStep.
From Live Require Twins.
From Least Require Domain.
From Weave Require Prefix Stretch Iter Walk.
From Weave Require Import Witness.
From Chord Require Triple.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition hit env:=find_decl Twins.z env=
  Some (entry exposed Twins.z [] (paint (arr b op)) (Domain.value b Iter.pass)).
Definition run mode env ps g x f m t:=
  run_whnf_rounds m (step mode env ps g f) (Walk.state x t).

Definition skips z y h w:=forall mode env ps g x f m,hit env -> h+2<=f ->
  run mode env ps g x f m z=run mode env ps g x f (m-w) y.

Definition acts t h w := 1<=w /\ forall y,exists z,
  Prefix.trace h (body (Arrows.app t y)) (body (Arrows.app (var 0) z)) /\
  skips z y h (w-1).

Lemma self y h : skips y y h 0.
Proof. unfold skips. intros. now rewrite Nat.sub_0_r. Qed.

Lemma variable : acts (var 0) 0 1.
Proof.
  split;[lia|]. intro y. exists y. split;[|apply self].
  constructor. right. exists 0,[body y]. reflexivity.
Qed.

Lemma compose z y r h d e : skips z y h d -> skips y r h e -> skips z r h (d+e).
Proof.
  intros one two mode env ps g x f m ok le.
  rewrite one,two by assumption. now rewrite Nat.sub_add_distr.
Qed.

Lemma advance t h w : acts t h w -> forall y,skips (Arrows.app t y) y h w.
Proof.
  intros [positive step] y. destruct (step y) as (z&prefix&tail).
  intros mode env ps g x f [|m] ok le;[reflexivity|].
  transitivity (run mode env ps g x f m z).
  - unfold run,Walk.state. cbn [run_whnf_rounds].
    now rewrite (@Stretch.next mode env ps g x h _ _ f ok prefix le).
  - replace (S m-w) with (m-(w-1)) by lia. now apply tail.
Qed.

Lemma iter t h w : acts t h w -> forall n y,skips (Triple.iter n t y) y h (n*w).
Proof.
  intro op. induction n;intro y;[apply self|].
  exact (@compose _ _ _ _ _ _ (@advance t h w op _) (IHn y)).
Qed.

Lemma wrap q t h w :
  (forall y z,Prefix.trace h (body (Arrows.app t y)) z ->
    Prefix.trace (S h) (body (Arrows.app q y)) z) ->
  acts t h w -> acts q (S h) w.
Proof.
  intros prefix [pos op]. split;[assumption|]. intro y.
  destruct (op y) as (z&tr&tail). exists z. split;[now apply prefix|].
  intros mode env ps g x f m ok le. apply tail;[assumption|lia].
Qed.

Print Assumptions self.
Print Assumptions variable.
Print Assumptions compose.
Print Assumptions advance.
Print Assumptions iter.
Print Assumptions wrap.
