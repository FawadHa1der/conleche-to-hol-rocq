(** Exact scope of packed substitution for checked equality.
    Substitution preserves both local programs and replaces either or
    both spines by ones with the same respective summaries. A changed
    alpha bit matters precisely in the interval below. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.
From Joint Require BottomDecision BottomRawInfer CallEqualRaw CallEqualCost CallEqualSemantic.
From Joint Require Import SpineCompact.
From Joint Require BottomSelfRaw SpineEqual.

Local Unset Lia Cache.

Definition window (x y:sample) f :=
  match snd x,snd y with
  | returns a,returns b =>
    BottomCompare.same a b=true /\
    Nat.max (Nat.max (S (fst x)) (S (fst y))) (BottomCompare.bill a b)<=f<BottomSelfRaw.fee a b
  | _,_ => False
  end.

Lemma bit_test k n f (p q:bool) : 1<=k ->
  ((if Nat.max k (if p then 1 else n)<=?f then Accept tt else Decline OutOfFuel)=
   (if Nat.max k (if q then 1 else n)<=?f then Accept tt else Decline OutOfFuel) <->
   p=q \/ ~(k<=f<n)).
Proof.
  intro pos. destruct p,q;try (split;[now left|reflexivity]).
  all: destruct (Nat.leb_spec (Nat.max k 1) f),(Nat.leb_spec (Nat.max k n) f);
    split;try reflexivity;try discriminate;try (right;lia).
  all: intros [bad|bad];[discriminate|lia].
Qed.

Lemma measured t u p q x y f :
  (CallEqualCost.response (CallEqualCost.assess t u x y) f=
   CallEqualCost.response (CallEqualCost.assess p q x y) f <->
   core_alpha_eq t u=core_alpha_eq p q \/ ~window x y f).
Proof.
  unfold CallEqualCost.response,CallEqualCost.assess,window.
  destruct x as [k [a|e]],y as [j [b|r]];cbn [fst snd];
    try (split;[tauto|reflexivity]).
  destruct (BottomCompare.same a b).
  - cbn [fst snd]. unfold CallEqualRaw.fee.
    rewrite bit_test by lia. tauto.
  - split;[right;intros [bad _];discriminate|reflexivity].
Qed.

Lemma empty es : pack es=None <-> es=[].
Proof.
  destruct es as [|e es];[split;reflexivity|].
  change (compose (single e) (pack es)=None <-> e::es=[]).
  destruct (pack es) as [[a s]|];split;discriminate.
Qed.

Lemma nonlocal G es t ds u : es<>[] \/ ds<>[] ->
  SpineEqual.forecast G es t ds u=
  CallEqualCost.assess (term es t) (term ds u) (cost es G t) (cost ds G u).
Proof. destruct es,ds;try reflexivity;tauto. Qed.

Theorem equality env G es ds ps qs t u f :
  Forall (found env) es -> Forall (found env) ds ->
  Forall (found env) ps -> Forall (found env) qs ->
  pack es=pack ps -> pack ds=pack qs ->
  (check_defeq f env [] (ctx G) (term es t) (term ds u)=
   check_defeq f env [] (ctx G) (term ps t) (term qs u) <->
   core_alpha_eq (term es t) (term ds u)=core_alpha_eq (term ps t) (term qs u) \/
   ~window (cost es G t) (cost ds G u) f).
Proof.
  intros l r l' r' left right. rewrite !SpineEqual.public by assumption.
  assert (el:es=[] <-> ps=[]) by now rewrite <-!empty,left.
  assert (er:ds=[] <-> qs=[]) by now rewrite <-!empty,right.
  assert (cases : (es=[] /\ ds=[]) \/ (es<>[] \/ ds<>[])).
  { destruct es,ds;try (right;left;discriminate);try (right;right;discriminate);tauto. }
  destruct cases as [[a b]|either].
  - pose proof (proj1 el a). pose proof (proj1 er b). subst. split;[now left|reflexivity].
  - rewrite !nonlocal by tauto.
    rewrite !packed,left,right. apply measured.
Qed.

Print Assumptions bit_test.
Print Assumptions measured.
Print Assumptions empty.
Print Assumptions nonlocal.
Print Assumptions equality.
