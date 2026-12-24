(** One saved family declaration gives literal equality of the entire
    checking outcome. A valid chunked history containing the small
    recursor supplies both this lookup and the semantic interface. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.
From Joint Require HorizonTag.
From Joint Require HorizonReverse.
From Joint Require HorizonCompare.
From Joint Require HorizonInfer.
From LeanPort Require Import Primitives.
From Joint Require Import PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  LabelledProgram CallReader MotiveDeclHistory Universal AfterBase AfterWorld
  AfterProgram AfterHistory AfterBatch.
From Joint Require GateAdmit AfterRunReserved.
From Joint Require HorizonRaw.
Definition test e bit G t u f :=
  check_defeq f e [] (context_of bit G) (body bit t) (body bit u).

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Variable bit : nat -> bool.

Theorem transfer G t u f :
  test e bit G t u f = AtomEquality.test bit G t u f.
Proof.
  pose proof (AtomCost.source bit G t) as first.
  pose proof (AtomCost.source bit G u) as second.
  unfold test,AtomEquality.test,check_defeq.
  rewrite !(@HorizonInfer.public e live). unfold body. rewrite !AtomInfer.public.
  destruct (analyze bit G t) as [m [a|err]],(analyze bit G u) as [n [b|d]];
    cbn [meaning fst snd] in *;destruct (S m <=? f),(S n <=? f);try reflexivity.
  cbn [outcome Syntax.bind].
  rewrite (@HorizonCompare.conversion e live bit a b f (context_of bit G)). rewrite AtomCheck.conversion.
  destruct (AtomCompare.bill bit a b <=? f);[|reflexivity].
  destruct (AtomCompare.same bit a b) eqn:out;[|reflexivity].
  apply AtomCompare.agrees in out.
  assert (lt : typed (compatible bit) G t a) by (apply AtomProof.of_synth;now symmetry).
  assert (rt : typed (compatible bit) G u a) by (apply AtomProof.of_synth;now rewrite out).
  pose proof (@AtomRaw.public bit G t u a f lt rt) as old.
  pose proof (@HorizonRaw.public e live bit G t u a f lt rt) as new.
  unfold body in old,new. now rewrite old,new.
Qed.

Theorem forecast G t u f :
  test e bit G t u f =
  if fst (AtomDecision.forecast bit G t u) <=? f
  then snd (AtomDecision.forecast bit G t u) else Decline OutOfFuel.
Proof. rewrite transfer. apply AtomDecision.public. Qed.
End Transport.

Section Semantic.
Context {e:environment} {tr:list VDecl} {E:VEnv} (formed:chunks e)
  (mem:In LimitGate.small e) (state:certified e tr E).
Let w := AfterWorld.from_history formed mem state.
Let live := AfterBase.family_lookup formed mem state.
Variable bit : nat -> bool.

Theorem inference G t f :
  (exists A, infer f e [] (context_of bit G) (body bit t)=Accept A) <->
  S (fst (analyze bit G t))<=f /\
  VExprWF E 0 (telescope bit G) (labelled (tag bit) t).
Proof.
  rewrite HorizonInfer.public by exact live.
  now rewrite AtomBridge.infer_success,(AfterProgram.inhabits bit w).
Qed.

Theorem checking G t a f :
  check f e [] (context_of bit G) (body bit t) (paint bit a)=Accept tt <->
  AtomCheck.price bit (analyze bit G t) a<=f /\
  VHasType E 0 (telescope bit G) (labelled (tag bit) t) (read_tree (tag bit) a).
Proof.
  rewrite HorizonInfer.checking by exact live. unfold body.
  now rewrite AtomCheck.accepted,(AfterProgram.accepted bit w).
Qed.

Theorem equality G t u f :
  test e bit G t u f = Accept tt <->
  fst (AtomDecision.forecast bit G t u)<=f /\
  VIsDefEqU E 0 (telescope bit G) (labelled (tag bit) t) (labelled (tag bit) u).
Proof.
  rewrite transfer by exact live.
  now rewrite AtomDecision.accepted,(AfterProgram.decision bit w).
Qed.

End Semantic.

Print Assumptions transfer.
Print Assumptions forecast.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions equality.
