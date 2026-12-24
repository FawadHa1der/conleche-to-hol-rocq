(** Factor a successful computation into the returned path and a
    residual correction. The core can stop just before delta. *)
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
From Joint Require Import JointRest JointSafety NestedActive ReadSubBeta BodyTyping.

Section Route.
Context {ds:environment} {ps:list name} {d:nat}.

Definition sim e y := forall X, read ps d e = Some X ->
  exists Y, read ps d y = Some Y /\ path ds X Y.
Definition ready y := forall Y, read ps d y = Some Y -> completed ds Y.
Definition stage e y := sim e y /\ (core_unfold ds ps y = Accept None -> ready y).

Lemma identity e : sim e e.
Proof. intros X rd. exists X. split;[exact rd|exact VRTC_rfl]. Qed.

Lemma link e h z : sim e h -> sim h z -> sim e z.
Proof.
  intros left right X r. destruct (left X r) as [H [rh p]].
  destruct (right H rh) as [Z [rz q]]. exists Z. exact (conj rz (VRTC_trans p q)).
Qed.

Lemma through e h z : sim e h -> stage h z -> stage e z.
Proof. intros p [q rest]. exact (conj (link p q) rest). Qed.

Lemma tail xs : forall e y, sim e y -> sim (core_apps e xs) (core_apps y xs).
Proof.
  induction xs as [|a xs ih];intros e y h;[assumption|].
  apply ih. intros X rd. cbn [read] in rd.
  destruct (read ps d e) as [F|] eqn:r,(read ps d a) as [A|] eqn:v;try discriminate.
  injection rd as <-. destruct (h F r) as [Y [o p]].
  exists (VApp Y A). split;[cbn [read];now rewrite o,v|now apply lifted].
Qed.

Lemma batch n bi A b x xs :
  sim (core_apps (ELam n bi A b) (x::xs)) (core_beta (ELam n bi A b) (x::xs)).
Proof.
  intros X rd. destruct (@read_beta_batch ps d venv_empty 0 [] (rules ds) n bi A b x xs X rd)
    as (Y & Z & ry & step & rest).
  exists Y. split;[assumption|]. apply (paths venv_empty 0 []). exact (VRTC_head step rest).
Qed.

Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Lemma unfold_once x y : jump ds ps x y -> sim x y.
Proof.
  intros [n us xs e action]. apply tail.
  destruct (raw_delta action) as (c & value & ok & clear_c & val & ->).
  pose proof (proj1 (get_iff _ _ _ _ _) ok) as [find [_ [arity chk]]].
  destruct (transparent_rule formed clear_c (parsed state) (proj1 (lookup find))) as [v [r _]].
  destruct (concrete_body r) as (e & b & T & p & ex & _).
  rewrite val in p. injection p as <-.
  destruct (checks_read chk) as [ls a].
  assert (df : body ds n b) by (exists c,value;auto).
  destruct (stored formed state df) as (w & W & _ & recorded).
  pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
  destruct (VEnvWF_defeq_wf wf recorded) as (_ & _ & _ & closed & _).
  intros X rd. cbn [read] in rd. rewrite a in rd. injection rd as <-.
  exists (vinstL ls b). split.
  - rewrite instantiate_levels_correct. exact (deepen (Nat.le_0_l d) (read_subst arity a ex)).
  - exact (VRTC_single (JointPatterns.delta ls df closed)).
Qed.

Lemma take_one u M m i t P xs : entries ds Direct -> sim t (TypedIotaBridge.major P) ->
  sim (core_apps (redex u M m i t) xs) (core_apps (EApp m P) xs).
Proof.
  intros hit sub. apply tail. intros X rd.
  cbn [redex ExecutableIota.call ExecutableIota.start Singleton.argument Singleton.indexed read arguments] in rd.
  destruct (vlevel_of_level ps u) as [v|], (read ps d M) as [F|];try discriminate.
  destruct (read ps d m) as [f|] eqn:a, (read ps d i) as [I'|],
    (read ps d t) as [Y|] eqn:t';try discriminate.
  injection rd as <-. destruct (sub _ t') as [Z [z p]].
  cbn [TypedIotaBridge.major read arguments] in z.
  destruct (read ps d P) as [R|] eqn:b; [|discriminate].
  injection z as <-. exists (VApp f R). split;[cbn [read];now rewrite a,b|].
  exact (VRTC_tail (forced (single_demand [v] F f I' hit) p) (first [v] F f I' [] R hit)).
Qed.

Lemma take_two u M l r i t b w xs : both ds -> sim t (TwinStep.ctor b w) ->
  sim (core_apps (TwinStep.call u M l r i t) xs) (core_apps (side b l r) xs).
Proof.
  intros hit sub. apply tail. intros X rd. cbn [TwinStep.call read arguments] in rd.
  destruct (vlevel_of_level ps u) as [v|],(read ps d M) as [D|];try discriminate.
  destruct (read ps d l) as [L'|] eqn:a,(read ps d r) as [R'|] eqn:c,
    (read ps d i) as [I'|], (read ps d t) as [Y|] eqn:rt;try discriminate.
  injection rd as <-. destruct (sub _ rt) as [Z [z p]].
  cbn [TwinStep.ctor read arguments] in z. destruct (vlevel_of_level ps w) as [q|];[|discriminate].
  injection z as <-. exists (side b L' R'). split;[destruct b;assumption|].
  exact (VRTC_tail (forced (twin_demand [v] D L' R' I' hit) p)
    (second [v] D L' R' I' b [q] hit)).
Qed.
End Route.

Print Assumptions identity.
Print Assumptions link.
Print Assumptions through.
Print Assumptions tail.
Print Assumptions batch.
Print Assumptions unfold_once.
Print Assumptions take_one.
Print Assumptions take_two.
