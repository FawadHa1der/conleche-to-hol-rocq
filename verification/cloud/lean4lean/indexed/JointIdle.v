(** Non-active heads stop in a full normal form, provided the final
    delta check missed. In particular underapplication never inspects
    an argument that could become a major after a further application. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.
From Joint Require Import JointRest JointSafety NestedActive ReadSubBeta.
From Joint Require Import JointRoute JointStop.

Section Idle.
Context {ds:environment} {ps:list name} {d:nat}.

Lemma spare xs : forall h X, read ps d h = Some X ->
  still ds X -> room ds X (length xs) -> @ready ds ps d (core_apps h xs).
Proof.
  induction xs as [|a xs ih];intros h X rd nf open' Y r.
  - change (read ps d h = Some Y) in r. rewrite rd in r. injection r as <-. now apply fresh.
  - destruct (@read_prefix ps d xs _ _ r) as [W q].
    cbn [read] in q. rewrite rd in q. destruct (read ps d a) as [A|] eqn:ra;[|discriminate].
    destruct (next A nf open') as [n t]. apply (ih (EApp h a) (VApp X A));try assumption.
    cbn [read]. now rewrite rd,ra.
Qed.

Lemma under n us c xs : get_constant ds ps n us = Accept c ->
  (inactive c \/ (c = Singleton.recAt Direct true /\ length xs <= 3) \/
    (c = small /\ length xs <= 4)) ->
  @stage ds ps d (core_apps (EConst n us) xs) (core_apps (EConst n us) xs).
Proof.
  intros get few. split;[apply identity|]. intros no Y rd.
  destruct (@read_prefix ps d xs _ _ rd) as [X r].
  cbn [read] in r. destruct (arguments ps us) as [vs|] eqn:v;[|discriminate]. injection r as <-.
  pose proof (proj1 (get_iff _ _ _ _ _) get) as [find _].
  apply (@spare xs (EConst n us) (VConst n vs));[cbn [read];now rewrite v| | |exact rd].
  - apply empty. intros B (q & e & f & kind & val & _).
    rewrite find in f. injection f as <-.
    unfold core_unfold in no. rewrite spine_apps in no. cbn [core_spine] in no.
    rewrite get in no. cbn [Syntax.bind] in no. unfold transparent in kind.
    destruct (decl_kind_of c);try contradiction;rewrite val in no;discriminate.
  - split;[discriminate|]. cbn [root width]. split.
    + intros hit eq. injection eq as ->. rewrite (proj1 hit) in find. injection find as <-.
      destruct few as [p|[[e k]|[e k]]];[contradiction|right;lia|discriminate].
    + intros hit eq. injection eq as ->. rewrite (rec_present hit) in find. injection find as <-.
      destruct few as [p|[[e k]|[e k]]];[contradiction|discriminate|right;lia].
Qed.

Lemma flat h xs :
  (match h with EBVar _ | ESort _ | EPi _ _ _ _ => True | _ => False end) ->
  @stage ds ps d (core_apps h xs) (core_apps h xs).
Proof.
  intro ok. split;[apply identity|]. intros _ Y rd.
  destruct (@read_prefix ps d xs _ _ rd) as [X r].
  apply (@spare xs h X r);[| |exact rd];
    destruct h;try contradiction;cbn [read] in r;
    repeat match type of r with
    | context [if ?p then _ else _] => destruct p
    | context [vlevel_of_level ps ?u] => destruct (vlevel_of_level ps u)
    | context [match read ps ?k ?t with _ => _ end] => destruct (read ps k t)
    end;try discriminate;injection r as <-.
  all: try solve [intros z step;inversion step].
  all: split;[discriminate|split;discriminate].
Qed.

Lemma lambda n bi A b : @stage ds ps d (ELam n bi A b) (ELam n bi A b).
Proof.
  split;[apply identity|]. intros _ Y rd. apply fresh. cbn [read] in rd.
  destruct (read ps d A),(read ps (S d) b);try discriminate. injection rd as <-.
  intros z step;inversion step.
Qed.
End Idle.

Print Assumptions spare.
Print Assumptions under.
Print Assumptions flat.
Print Assumptions lambda.
