(** Public checked equality on arbitrary annotated programs.
    Sound at every fuel. Complete at a computable sufficient bound. *)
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
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

Section Labels.
Variable bit : nat -> bool.

Definition test G t u f :=
  check_defeq f ds [] (context_of bit G) (body bit t) (body bit u).

Definition limit G t u :=
  let x:=analyze bit G t in let y:=analyze bit G u in
  Nat.max (S (Nat.max (fst x) (fst y)))
    (match snd x with returns a => 3+depth (shape a) | fails _ => 0 end).

Lemma supported t : core_supported ds (body bit t)=true.
Proof.
  induction t as [i|a t ih|x ix y iy];[reflexivity| |].
  - rewrite AtomProof.lambda. cbn [core_supported]. now rewrite AtomCheck.supported,ih.
  - change (core_supported ds (body bit x) && core_supported ds (body bit y) =true).
    now rewrite ix,iy.
Qed.

Lemma raw G t u a f :
  typed (compatible bit) G t a -> typed (compatible bit) G u a ->
  3+depth (shape a)<=f ->
  defeq f ds [] (context_of bit G) (body bit t) (body bit u)=Accept true.
Proof.
  intros ht hu le. destruct f;[lia|].
  unfold defeq. rewrite !supported. exact (@AtomCongruence.equal bit G G t u a (S f) ht hu eq_refl le).
Qed.

Lemma reflect G t u f :
  test G t u f=Accept tt -> DLeafDecide.compare bit G t u=true.
Proof.
  unfold test,check_defeq,body,DLeafDecide.compare.
  rewrite !AtomInfer.public,<-!AtomCost.source.
  destruct (analyze bit G t) as [m [a|e]],(analyze bit G u) as [n [b|d]];
    cbn [fst snd meaning];destruct (S m <=? f),(S n <=? f);try discriminate.
  cbn [outcome Syntax.bind]. rewrite AtomCheck.conversion.
  destruct (AtomCompare.bill bit a b <=? f);[|discriminate].
  destruct (AtomCompare.same bit a b) eqn:out;[|discriminate].
  apply AtomCompare.agrees in out. destruct (eq_formula (classify bit a) (classify bit b));congruence.
Qed.

Lemma complete G t u f :
  limit G t u<=f -> DLeafDecide.compare bit G t u=true -> test G t u f=Accept tt.
Proof.
  pose proof (AtomCost.source bit G t) as first.
  pose proof (AtomCost.source bit G u) as second.
  unfold limit,test,check_defeq,body,DLeafDecide.compare.
  rewrite !AtomInfer.public,<-first,<-second.
  destruct (analyze bit G t) as [m [a|e]],(analyze bit G u) as [n [b|d]];
    cbn [meaning fst snd] in *;intros room good;try discriminate.
  destruct (eq_formula (classify bit a) (classify bit b)) as [eq|bad];[|discriminate].
  rewrite (proj2 (Nat.leb_le (S m) f) ltac:(lia)),(proj2 (Nat.leb_le (S n) f) ltac:(lia)).
  cbn [Syntax.bind outcome]. rewrite <-(@AtomProof.paints bit a b eq).
  assert (same : defeq f ds [] (context_of bit G) (paint bit a) (paint bit a)=Accept true).
  { destruct f;[lia|]. unfold defeq. rewrite AtomCheck.supported.
    exact (@AtomProof.reflexive bit a (S f) _ ltac:(lia)). }
  rewrite same. cbn [Syntax.bind require].
  assert (lt : typed (compatible bit) G t a) by (apply AtomProof.of_synth;now symmetry).
  assert (rt : typed (compatible bit) G u a) by (apply AtomProof.of_synth;now rewrite eq).
  pose proof (@raw G t u a f lt rt ltac:(lia)) as done. unfold body in done.
  now rewrite done.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Definition related G t u :=
  VIsDefEqU E 0 (telescope bit G) (labelled (tag bit) t) (labelled (tag bit) u).

Theorem sound G t u f : test G t u f=Accept tt -> related G t u.
Proof.
  intro ok. unfold related. apply (DLeafDecide.decision bit formed state). exact (reflect ok).
Qed.

Theorem sufficient G t u f : limit G t u <= f ->
  (test G t u f=Accept tt <-> related G t u).
Proof.
  intro le. split;[apply sound|]. intro ok. apply complete;[assumption|].
  now apply (DLeafDecide.decision bit formed state).
Qed.

Theorem eventual G t u : (exists f, test G t u f=Accept tt) <-> related G t u.
Proof.
  split;[intros [f yes];exact (@sound G t u f yes)|].
  intro ok. exists (limit G t u). apply sufficient;[apply le_n|exact ok].
Qed.

End History.
End Labels.

Print Assumptions supported.
Print Assumptions raw.
Print Assumptions reflect.
Print Assumptions complete.
Print Assumptions sound.
Print Assumptions sufficient.
Print Assumptions eventual.
