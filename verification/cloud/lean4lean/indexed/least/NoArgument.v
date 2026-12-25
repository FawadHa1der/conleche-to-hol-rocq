(** A single assumption a -> a cannot head a well typed neutral
    application when a is false in the implication model. *)
From Stdlib Require Import List Arith Bool Lia.
From Joint Require Import Arrows WeakHead LabelledProgram BottomWorld DLeafAlgebra.
From Joint Require DLeafSimple DLeafDecide.
From Live Require Twins.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint holds (x:formula) : Prop :=
  match x with
  | arrow a b=>holds a -> holds b
  | _=>False
  end.
Definition valid a:=holds (DLeafSimple.classify bit a).

Lemma sound G t u : typed (DLeafSimple.compatible bit) G t u -> Forall valid G -> valid u.
Proof.
  induction 1 as [G i a slot|G a b t ty ih|G a f x b tf ihf tx ihx|G t a b ty ih eq].
  - intro all. rewrite Forall_forall in all. apply all. now apply nth_error_In with i.
  - intros all arg. apply ih. now constructor.
  - intro all. exact (ihf all (ihx all)).
  - unfold DLeafSimple.compatible in eq. unfold valid in *. now rewrite <-eq.
Qed.

Lemma impossible a x : ~valid a ->
  DLeafDecide.synth bit [arr a a] x<>Some (DLeafSimple.classify bit a).
Proof.
  intros no hit. destruct (@DLeafDecide.witness bit [arr a a] x _ hit) as (b&ty&eq).
  apply no. unfold valid. rewrite <-eq. apply (sound ty). constructor;[intro ok;exact ok|constructor].
Qed.

Theorem general a u t : ~valid a -> typed (DLeafSimple.compatible bit) [arr a a] t u ->
  (forall z,~wh_step (forget t) z) -> t=var 0 \/ exists b v,t=lam b v.
Proof.
  intro no. induction t as [i|b v ih|f ih x _] in u|-*;intros ty norm.
  - apply DLeafDecide.computes in ty. destruct i as [|[|i]];[now left|discriminate|discriminate].
  - right. now exists b,v.
  - apply DLeafDecide.computes in ty. cbn [DLeafDecide.synth] in ty.
    destruct (DLeafDecide.synth bit [arr a a] f) as [[p|r|d c]|] eqn:head;try discriminate.
    destruct (@DLeafDecide.witness bit [arr a a] f _ head) as (b&fn&_).
    assert (done:forall z,~wh_step (forget f) z).
    { intros z step. apply (norm (app z (forget x))). now apply wh_app. }
    exfalso. destruct (ih _ fn done) as [->|(l&v&->)].
    + injection head as <- _.
      destruct (DLeafDecide.synth bit [arr a a] x) as [k|] eqn:arg;[|discriminate].
      destruct (DLeafDecide.eq_formula _ _) as [<-|];[|discriminate].
      exact (@impossible a x no arg).
    + apply (norm (Arrows.sub 0 (forget x) (forget v))). constructor.
Qed.

Theorem canonical u t : typed (DLeafSimple.compatible bit) [Twins.b] t u ->
  (forall z,~wh_step (forget t) z) -> t=var 0 \/ exists a v,t=lam a v.
Proof. exact (@general Twins.a u t (fun h=>h)). Qed.

Print Assumptions sound.
Print Assumptions impossible.
Print Assumptions general.
Print Assumptions canonical.
