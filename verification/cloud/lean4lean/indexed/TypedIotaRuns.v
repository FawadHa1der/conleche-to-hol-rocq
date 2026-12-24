(** Replace a global passivity test by separate tests on the major and
    the instantiated branch. An unbounded number of beta/delta steps
    may surround the one Direct rule, within the public budgets. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream BodyChecks BodyCalc
  RunHeadDelta RunHeadReflect RunHeadGate ConvertSweep ConvertGrade
  TypedIotaBridge.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Search.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E) {d:nat} {g:Syntax.context}
  (local:slots g d).

Lemma segment allow f x y :
  gate allow ds x = true -> whnf f ds ps g x = Accept y ->
  @preserves E ps d x y.
Proof.
  intros p ok X r.
  destruct (public_sound formed state local (gate_passive (ps:=ps) p) r ok)
    as (_ & Y & q & all).
  exists Y. split; [assumption|]. intro G. exact (proj2 (all G)).
Qed.

Theorem via_constructor u M m i t P xs allow next f h k y :
  entries ds Direct ->
  gate allow ds t = true -> whnf f ds ps g t = Accept (major P) ->
  meet k ds ps i P = true ->
  gate next ds (core_apps (EApp m P) xs) = true ->
  whnf h ds ps g (core_apps (EApp m P) xs) = Accept y ->
  @preserves E ps d (core_apps (redex u M m i t) xs) y.
Proof.
  intros hit a b c e z.
  exact (compose (@tail ds tr E ps formed state hit d u M m i t P xs k
    (segment a b) c) (segment e z)).
Qed.
End Search.

(** In the seven-action admitted stream, a theorem computes via a
    specialized identity and a transparent definition to C (p one).
    Give the recursor a beta-wrapped index and a transparent branch. *)
Definition motive := ELam Singleton.ix BDefault prop
  (ELam Singleton.major BDefault (EApp Singleton.B (EBVar 0)) (target one)).
Definition minor := ELam Singleton.field BDefault prop (value one).
Definition index := wrap (p one).
Definition call := redex LZero motive minor index source.
Definition output := EApp (EApp motive index) source.

Theorem concrete :
  gate names ds call = false /\
  meet 0 ds [] index (p one) = false /\
  meet 1 ds [] index (p one) = true /\
  grade (meet 2 ds []) ds [] [] call = Some output /\
  infer 10 ds [] empty_context call = Accept output /\
  whnf 10 ds [] empty_context call = Accept (make one) /\
  check_defeq 10 ds [] empty_context call (make one) = Accept tt.
Proof. repeat split; reflexivity. Qed.

Theorem reflected :
  exists A X Y T, rebuild ds = Some A /\
    read [] 0 call = Some X /\ read [] 0 (make one) = Some Y /\
    read [] 0 output = Some T /\ VIsDefEq A 0 [] X Y T.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & A & _ & state & formed & built & _).
  destruct (@ConvertGrade.typed ds tr A [] formed state 2 call [] [] output
    eq_refl I eq_refl) as (X & T & src & ty & proof).
  assert (sg : slots empty_context 0) by (intros i impossible;inversion impossible).
  assert (hit : entries ds Direct) by (split;reflexivity).
  destruct (@via_constructor ds tr A [] formed state 0 empty_context sg
    LZero motive minor index source (p one) [] names names 3 4 1 (make one)
    hit eq_refl eq_refl eq_refl eq_refl eq_refl X src) as [Y [out eq]].
  exists A,X,Y,T. exact (conj built (conj src (conj out (conj ty (eq [] T I proof))))).
Qed.

Print Assumptions segment.
Print Assumptions via_constructor.
Print Assumptions concrete.
Print Assumptions reflected.
