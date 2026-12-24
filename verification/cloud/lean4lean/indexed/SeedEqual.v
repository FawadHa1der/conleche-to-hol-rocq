(** Public equality for independent finite expansions, including
    named seeds. A bare pair of local terms keeps its own quick
    comparison. Every other pair goes through proof irrelevance
    after the alpha test, with no reserved-name side condition. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView AtomCost BottomCost
  PrefixMatchBridge MotiveDeclHistory SeedGraph SeedInfer.
From Joint Require BottomCompare BottomCheck BottomPublic BottomDecision BottomRaw
  CallEqualRaw CallEqualCost CallEqualSemantic SeedCheck SeedEqualRaw.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition forecast G x y :=
  match x,y with
  | seed t,seed u=>BottomDecision.forecast G t u
  | _,_=>CallEqualCost.assess (raw_term x) (raw_term y) (cost x G) (cost y G)
  end.

Lemma mixed env G x y f k j : linked env k x -> linked env j y ->
  SeedEqualRaw.mixed x y ->
  check_defeq f env [] (ctx G) (raw_term x) (raw_term y)=
    CallEqualCost.response
      (CallEqualCost.assess (raw_term x) (raw_term y) (cost x G) (cost y G)) f.
Proof.
  intros left right mix. unfold check_defeq,CallEqualCost.response,CallEqualCost.assess.
  rewrite (@SeedInfer.inference env x G f k left),(@SeedInfer.inference env y G f j right).
  pose proof (fun a=>@SeedEqualRaw.observed env G x a k left) as lt.
  pose proof (fun b=>@SeedEqualRaw.observed env G y b j right) as rt.
  destruct (cost x G) as [m [a|e]],(cost y G) as [n [b|d]];cbn [fst snd] in lt,rt|-*;
    try rewrite !BottomRaw.budget;
    destruct (S m<=?f) eqn:l,(S n<=?f) eqn:r;try reflexivity;
    destruct (BottomCompare.same a b) eqn:out;
    cbn [fst snd];rewrite !BottomRaw.budget,l,r;try reflexivity.
  - cbn [outcome Syntax.bind]. rewrite BottomCheck.conversion,out.
    destruct (BottomCompare.bill a b<=?f);[|reflexivity].
    cbn [Syntax.bind require].
    rewrite (@SeedEqualRaw.raw env (ctx G) f _ _ a b (lt a eq_refl) (rt b eq_refl)
      (SeedEqualRaw.quick _ mix)).
    unfold CallEqualRaw.answer. rewrite out,orb_true_r.
    destruct (CallEqualRaw.fee (raw_term x) (raw_term y) a b<=?f);reflexivity.
  - cbn [outcome Syntax.bind]. rewrite BottomCheck.conversion,out.
    destruct (BottomCompare.bill a b<=?f);reflexivity.
Qed.

Theorem public env G x y f k j : linked env k x -> linked env j y ->
  check_defeq f env [] (ctx G) (raw_term x) (raw_term y)=
    CallEqualCost.response (forecast G x y) f.
Proof.
  intros l r. pose proof (@mixed env G x y f k j l r) as run.
  destruct x as [t| |],y as [u| |];[exact (BottomDecision.public env G t u f)|..].
  all: exact (run I).
Qed.

Theorem timeout env G x y f k j : linked env k x -> linked env j y ->
  (check_defeq f env [] (ctx G) (raw_term x) (raw_term y)=Decline OutOfFuel <->
   f<fst (forecast G x y)).
Proof.
  intros l r. pose proof (@public env G x y f k j l r) as run.
  destruct x as [t| |],y as [u| |];[exact (BottomDecision.timeout env G t u f)|..].
  all: rewrite run;apply CallEqualCost.timeout.
Qed.

Section Certified.
Variables (env:environment) (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma describes G z k : linked env k z ->
  CallEqualSemantic.describes E G (view z) (cost z G).
Proof.
  intro hit. split;[exact (@SeedCheck.recover env tr E state G z k hit)|].
  intro a. exact (@SeedCheck.sound env tr E state G z k a hit).
Qed.

Theorem equality G x y f k j : linked env k x -> linked env j y ->
  (check_defeq f env [] (ctx G) (raw_term x) (raw_term y)=Accept tt <->
   fst (forecast G x y)<=f /\ VIsDefEqU E 0 (telescope G) (view x) (view y)).
Proof.
  intros l r. pose proof (@public env G x y f k j l r) as run.
  pose proof (@CallEqualSemantic.equivalent E wf inj G _ _ _ _
    (@describes G x k l) (@describes G y j r)) as eq.
  destruct x as [t| |],y as [u| |];[exact (@BottomPublic.equality env E wf inj 0 G t u f)|..].
  all: rewrite run;unfold forecast;now rewrite CallEqualCost.accepted,eq.
Qed.
End Certified.

Print Assumptions mixed.
Print Assumptions public.
Print Assumptions timeout.
Print Assumptions describes.
Print Assumptions equality.
