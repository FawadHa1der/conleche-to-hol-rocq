(** A variable alone or a lambda when an assumption cannot be applied. *)
From Stdlib Require Import List Arith Bool Lia.
From Joint Require Import Arrows WeakHead LabelledProgram BottomWorld DLeafAlgebra.
From Joint Require DLeafSimple DLeafDecide.
From Least Require Import NoArgument.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma impossible a b x : ~valid a ->
  DLeafDecide.synth bit [arr a b] x<>Some (DLeafSimple.classify bit a).
Proof.
  intros no hit. destruct (@DLeafDecide.witness bit [arr a b] x _ hit) as (r&ty&eq).
  apply no. unfold valid. rewrite <-eq. apply (sound ty). constructor;[intro ok;exfalso;apply no;exact ok|constructor].
Qed.

Theorem general u a b t : ~valid a -> typed (DLeafSimple.compatible bit) [arr a b] t u ->
  (forall z,~wh_step (forget t) z) -> t=var 0 \/ exists b v,t=lam b v.
Proof.
  intro no. induction t as [i|l v ih|f ih x _] in u|-*;intros ty norm.
  - apply DLeafDecide.computes in ty. destruct i as [|[|i]];[now left|discriminate|discriminate].
  - right. now exists l,v.
  - apply DLeafDecide.computes in ty. cbn [DLeafDecide.synth] in ty.
    destruct (DLeafDecide.synth bit [arr a b] f) as [[p|r|d c]|] eqn:head;try discriminate.
    destruct (@DLeafDecide.witness bit [arr a b] f _ head) as (h&fn&_).
    assert (done:forall z,~wh_step (forget f) z).
    { intros z step. apply (norm (app z (forget x))). now apply wh_app. }
    exfalso. destruct (ih _ fn done) as [->|(l&v&->)].
    + injection head as <- _.
      destruct (DLeafDecide.synth bit [arr a b] x) as [k|] eqn:arg;[|discriminate].
      destruct (DLeafDecide.eq_formula _ _) as [<-|];[|discriminate].
      exact (@impossible a b x no arg).
    + apply (norm (Arrows.sub 0 (forget x) (forget v))). constructor.
Qed.

Theorem atom u j t : typed (DLeafSimple.compatible bit) [leaf j] t u ->
  (forall z,~wh_step (forget t) z) -> t=var 0 \/ exists b v,t=lam b v.
Proof.
  induction t as [i|l v ih|f ih x _] in u|-*;intros ty norm.
  - apply DLeafDecide.computes in ty. destruct i as [|[|i]];[now left|discriminate|discriminate].
  - right. now exists l,v.
  - apply DLeafDecide.computes in ty. cbn [DLeafDecide.synth] in ty.
    destruct (DLeafDecide.synth bit [leaf j] f) as [[p|r|d c]|] eqn:head;try discriminate.
    destruct (@DLeafDecide.witness bit [leaf j] f _ head) as (h&fn&_).
    assert (done:forall z,~wh_step (forget f) z).
    { intros z step. apply (norm (app z (forget x))). now apply wh_app. }
    exfalso. destruct (ih _ fn done) as [->|(l&v&->)].
    + discriminate.
    + apply (norm (Arrows.sub 0 (forget x) (forget v))). constructor.
Qed.


Print Assumptions impossible.
Print Assumptions general.
Print Assumptions atom.
