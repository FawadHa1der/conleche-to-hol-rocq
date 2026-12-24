(** Joint specification of two public queries at the same linked program.
    Charge for type checking is explicit. Reduction has existential depth
    fuel but a fixed round limit, independent of the size of the history. *)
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

From Joint Require Import PrefixMatchBridge MotiveDeclHistory.
From Joint Require SpineRun SpineAdmit SpineType BottomCheck PolicyTrace.

From Joint Require Import PolicyHistory.

Lemma bindings G : slots (ctx G) (length G).
Proof.
  intros i lt. apply nth_error_Some in lt. destruct (nth_error G i) eqn:e;[|contradiction].
  eexists. exact (@BottomRawInfer.slot G i t e).
Qed.

Definition joint env G w t c f y :=
  check f env [] (ctx G) (wrap w (body t)) (paint c)=Accept tt /\
  exists fuel,whnf fuel env [] (ctx G) (wrap w (body t))=Accept y.
Definition spec E G w t c f y :=
  BottomCheck.price (SpineInfer.cost (map sig w) G t) c<=f /\
  VHasType E 0 (telescope G) (readback (map sig w) t) (A c) /\
  within NormalReduction w /\ output (target w) (body t) y.

Theorem public env tr E G a w t c f y :
  certified env tr E -> Forall (known env) (a::w) -> Arrows.scoped (length G) t ->
  (joint env G (a::w) t c f y <-> spec E G (a::w) t c f y).
Proof.
  intros state valid sc. unfold joint,spec.
  assert (pg:program (ctx G) (body t)) by (exists (length G),bottom,t;auto using bindings).
  rewrite (@normal env [] (ctx G) a w _ y pg (BottomRawInfer.support env t) valid),
    <- (same (a::w) t),(@SpineType.checking env tr E state _ G t c f (signatures valid)).
  tauto.
Qed.

Theorem history env xs fuel out a w :
  PrefixMatchStream.chunks env -> realizable env -> SpineRun.linked env xs ->
  check_declarations fuel env (map SpineRun.request xs)=Accept out ->
  Forall (available env xs) (a::w) ->
  exists tr E,certified out tr E /\
    forall G t c f y,Arrows.scoped (length G) t ->
      (joint out G (a::w) t c f y <-> spec E G (a::w) t c f y).
Proof.
  intros parts real link done input_ok.
  pose proof (@links env xs fuel out _ link done input_ok) as valid.
  destruct (proj1 (@SpineRun.replay env xs fuel out parts link) (conj real done))
    as [_ [[tr [E state]] _]].
  exists tr,E. split;[exact state|]. intros. now apply (@public out tr E).
Qed.

Print Assumptions bindings.
Print Assumptions public.
Print Assumptions history.
