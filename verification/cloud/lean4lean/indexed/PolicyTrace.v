(** Evaluate the labelled source selected by a linked spine.
    Neither a typing derivation nor a reader is needed for the method. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

Lemma labelled p t y : image (emit p t) y <->
  exists u, VRTClosure labelled_wh t u /\ y=emit p u /\ forall v,~wh_step (forget u) v.
Proof.
  unfold image. rewrite raw_image. split.
  - intros [[u [path ->]] norm]. exists u. rewrite <- raw_normal with (p:=p);auto.
  - intros [u [path [-> norm]]]. split;[now exists u|now apply raw_normal].
Qed.

Lemma reaches p t : (exists y,image (emit p t) y) <-> wh_halts (forget t).
Proof.
  split.
  - intros [y hit]. rewrite labelled in hit. destruct hit as (u & path & _ & norm).
    exists (forget u). rewrite forget_image. split;[now exists u|assumption].
  - intros [v [path norm]]. rewrite forget_image in path. destruct path as [u [path <-]].
    exists (emit p u). rewrite labelled. now exists u.
Qed.

Definition observes z (t:tm unit) :=
  match z with
  | input => wh_halts t
  | restart u => wh_halts (forget u)
  | stuck _ => True
  end.

Lemma reading z p t : (exists y,output z (emit p t) y) <-> observes z (forget t).
Proof.
  destruct z;cbn [observes output];try apply reaches.
  split;[auto|intro; eexists;reflexivity].
Qed.

Theorem halts mode env ps g k p t a w :
  slots g k -> Arrows.scoped k t -> Forall (known env) (a::w) ->
  ((exists y,returns mode env ps g (a::w) (emit p t) y) <->
    within mode (a::w) /\ observes (target (a::w)) (forget t)).
Proof.
  intros sg sc valid. assert (pg:program g (emit p t)) by (exists k,p,t;auto).
  rewrite <- (reading (target (a::w)) p t). split.
  - intros [y eq]. apply (@exact mode env ps g a w _ y pg valid) in eq. firstorder.
  - intros [room [y ok]]. exists y. now apply (@exact mode env ps g a w _ y pg valid).
Qed.

Theorem public_halts env ps g k p q t a w :
  slots g k -> Arrows.scoped k t -> reads ps k p q -> Forall (known env) (a::w) ->
  ((exists f y,whnf f env ps g (wrap (a::w) (emit p t))=Accept y) <->
    within NormalReduction (a::w) /\ observes (target (a::w)) (forget t)).
Proof.
  intros sg sc rd valid. assert (pg:program g (emit p t)) by (exists k,p,t;auto).
  rewrite <- (@halts NormalReduction env ps g k p t a w sg sc valid).
  pose proof (read_supported (emit_read rd sc) env) as ok.
  split.
  - intros [f [y eq]]. exists y. rewrite (@exact NormalReduction env ps g a w _ y pg valid).
    apply (@normal env ps g a w _ y pg ok valid). now exists f.
  - intros [y eq]. rewrite (@exact NormalReduction env ps g a w _ y pg valid) in eq.
    apply (@normal env ps g a w _ y pg ok valid) in eq as [f hit]. now exists f,y.
Qed.

Print Assumptions labelled.
Print Assumptions reaches.
Print Assumptions reading.
Print Assumptions halts.
Print Assumptions public_halts.
