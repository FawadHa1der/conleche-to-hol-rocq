(** A constructor test that missed cannot become a hit when we finish
    the ignored work in the public result of a major call. *)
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
From Joint Require Import JointRoute.

Lemma read_name ps d z n vs : read ps d z = Some (VConst n vs) ->
  exists us, z = EConst n us.
Proof.
  destruct z; cbn [read]; intro h; try discriminate;
    repeat match type of h with
    | context [if ?p then _ else _] => destruct p
    | context [vlevel_of_level ps ?u] => destruct (vlevel_of_level ps u)
    | context [arguments ps ?us] => destruct (arguments ps us)
    | context [match read ps ?k ?t with _ => _ end] => destruct (read ps k t)
    end; try discriminate.
  injection h; intros; subst. eauto.
Qed.

Lemma no_pack ps d z Z : read ps d z = Some Z -> field_at z = None ->
  forall vs P, Z <> cons vs P.
Proof.
  intros r miss vs P ->. destruct (read_app_shape r) as (f & x & -> & rf & _).
  destruct (read_name rf) as [us ->]. discriminate.
Qed.

Lemma no_atom ps d z Z : read ps d z = Some Z -> tag_of z = None ->
  forall b vs, Z <> atom b vs.
Proof.
  intros r miss b vs ->. destruct (read_name r) as [us ->]. destruct b;discriminate.
Qed.

Print Assumptions read_name.

Section Completion.
Context {ds:environment} {ps:list name} {d:nat}.

Lemma miss_one u M m i t xs z :
  entries ds Direct -> @sim ds ps d t z -> @ready ds ps d z -> field_at z = None ->
  @stage ds ps d (core_apps (redex u M m i t) xs) (core_apps (redex u M m i t) xs).
Proof.
  intros hit sub complete miss. split;[apply identity|]. intros _ X rd.
  destruct (@read_prefix ps d xs _ _ rd) as [A r]. pose proof r as head.
  cbn [redex ExecutableIota.call ExecutableIota.start Singleton.argument Singleton.indexed read arguments] in r.
  destruct (vlevel_of_level ps u) as [v|], (read ps d M) as [F|];try discriminate.
  destruct (read ps d m) as [f|], (read ps d i) as [I'|],
    (read ps d t) as [Y|] eqn:t';try discriminate.
  injection r as <-. destruct (sub _ t') as [Z [rz p]].
  destruct (complete Z rz) as [W [nf h]].
  destruct (prepend (single_demand [v] F f I' hit) (VRTC_trans p (finish h)) nf)
    as [a repair].
  - intros us N g j vs P _ eq. subst W. exact (no_pack rz miss (narrow h ltac:(cbn;lia))).
  - discriminate.
  - exact (apps head a repair rd).
Qed.

Lemma miss_two u M l r i t xs z :
  both ds -> @sim ds ps d t z -> @ready ds ps d z -> tag_of z = None ->
  @stage ds ps d (core_apps (TwinStep.call u M l r i t) xs) (core_apps (TwinStep.call u M l r i t) xs).
Proof.
  intros hit sub complete miss. split;[apply identity|]. intros _ X rd.
  destruct (@read_prefix ps d xs _ _ rd) as [A r0]. pose proof r0 as head.
  cbn [TwinStep.call read arguments] in r0.
  destruct (vlevel_of_level ps u) as [v|],(read ps d M) as [D|];try discriminate.
  destruct (read ps d l) as [L'|],(read ps d r) as [R'|],
    (read ps d i) as [I'|],(read ps d t) as [Y|] eqn:rt;try discriminate.
  injection r0 as <-. destruct (sub _ rt) as [Z [rz p]].
  destruct (complete Z rz) as [W [nf h]].
  destruct (prepend (twin_demand [v] D L' R' I' hit) (VRTC_trans p (finish h)) nf)
    as [a repair].
  - discriminate.
  - intros us N g j c b vs _ eq. subst W. exact (no_atom rz miss (narrow h ltac:(cbn;lia))).
  - exact (apps head a repair rd).
Qed.
End Completion.

Print Assumptions no_pack.
Print Assumptions no_atom.
Print Assumptions miss_one.
Print Assumptions miss_two.
