(** Exact correspondence with declarative typing and validation of
    the proposed history. The executable context contains assumptions
    at the specified types, with the newest one first. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.

Section Labels.
Variable bit : nat -> bool.

Lemma infer_success G t f :
  (exists a, infer f ds [] (context_of bit G) (body bit t)=Accept a) <->
  S (fst (analyze bit G t)) <= f /\ DLeafDecide.synth bit G t<>None.
Proof.
  unfold body. rewrite AtomInfer.public,<-AtomCost.source.
  destruct (analyze bit G t) as [k [b|e]];cbn [meaning fst snd].
  all: destruct (Nat.leb_spec (S k) f);split.
  all: try (intros [a eq];discriminate).
  all: try (intros [bad h];first [lia|congruence]).
  - intros. split;[assumption|discriminate].
  - intros. eexists. reflexivity.
Qed.

Lemma admitted s t a f out : s<>assumption -> Arrows.scoped 0 t ->
  (admit f ds (request bit s t a)=Accept out <->
   budget bit s t a<=f /\ out=put bit s t a /\
   DLeafDecide.synth bit [] t=Some (classify bit a)).
Proof.
  intros val sc. rewrite (@AtomAdmit.public bit s t a f val sc),<-AtomCheck.success.
  destruct (Nat.leb_spec (budget bit s t a) f).
  - destruct (AtomCheck.decision bit (analyze bit [] t) a) as [[]|e|d];cbn [Syntax.bind].
    all: split;[intro ok;try discriminate;injection ok as <-;auto|intros [_ [-> e0]];try discriminate;reflexivity].
  - split;[discriminate|intros [bad _];lia].
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Theorem inference G t f :
  (exists a, infer f ds [] (context_of bit G) (body bit t)=Accept a) <->
  S (fst (analyze bit G t))<=f /\
  VExprWF E 0 (telescope bit G) (labelled (tag bit) t).
Proof.
  rewrite infer_success. split.
  - intros [enough ok]. split;[exact enough|].
    destruct (DLeafDecide.synth bit G t) as [a|] eqn:e;[|contradiction].
    destruct (@DLeafDecide.witness bit G t a e) as [T [typed _]].
    exact (ex_intro _ _ (proj2 (DLeafSimple.exact_type bit formed state G t T) typed)).
  - intros [enough typed]. split;[exact enough|]. intro bad.
    apply (DLeafDecide.missing bit formed state G t) in bad. contradiction.
Qed.

Theorem checking G t a f :
  check f ds [] (context_of bit G) (body bit t) (paint bit a)=Accept tt <->
  AtomCheck.price bit (analyze bit G t) a<=f /\
  VHasType E 0 (telescope bit G) (labelled (tag bit) t) (read_tree (tag bit) a).
Proof.
  unfold body. rewrite AtomCheck.accepted,(DLeafDecide.accepted bit formed state G t a). reflexivity.
Qed.

End History.

Lemma histories s t a : s<>assumption -> Arrows.scoped 0 t ->
  (realizable (put bit s t a) <-> DLeafDecide.synth bit [] t=Some (classify bit a)) /\
  (certifiable (put bit s t a) <-> DLeafDecide.synth bit [] t=Some (classify bit a)).
Proof.
  intros val sc.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold put. pose proof (@read_body bit t sc) as term.
  rewrite (history_iff state MotiveDeclOpaque.available (read_header bit a) term val),
    (certificate_iff state MotiveDeclOpaque.available (read_header bit a) term val),
    (DLeafDecide.accepted bit formed state [] t a). split;reflexivity.
Qed.

Theorem admission s t a f out : s<>assumption -> Arrows.scoped 0 t ->
  (admit f ds (request bit s t a)=Accept out <->
   budget bit s t a<=f /\ out=put bit s t a /\ realizable out /\ certifiable out).
Proof.
  intros val sc. rewrite (@admitted s t a f out val sc).
  destruct (@histories s t a val sc) as [real cert].
  split;intros [enough [-> rest]];rewrite ?real,?cert in *;tauto.
Qed.
End Labels.

Print Assumptions infer_success.
Print Assumptions admitted.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions histories.
Print Assumptions admission.
