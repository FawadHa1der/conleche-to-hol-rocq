(** Beta batches interleaved with transparent head equations, up to the
    first exposed lambda. An equation may carry an arbitrary list of
    arguments. The native hook guard is operational only. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ReadSubBeta SafeBeta BodyTyping
  PrefixMatchBridge PrefixMatchStream PrefixMatchDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive jump ds ps : expr -> expr -> Prop :=
| open_head n us xs b :
    core_unfold ds ps (EConst n us) = Accept (Some b) ->
    jump ds ps (core_apps (EConst n us) xs) (core_apps b xs).

Inductive route ds ps : expr -> expr -> nat -> Prop :=
| finish e n bi A b : VRTClosure raw e (ELam n bi A b) ->
    route ds ps e (ELam n bi A b) 1
| more e h z y r : VRTClosure raw e h -> jump ds ps h z ->
    core_reduce_native h = Accept None ->
    route ds ps z y r -> route ds ps e y (S r).

Section Certified.
Context {ds:environment} {tr:list VDecl} {A:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr A).
Let U := length ps.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).

(** Paired observations. Readability survives independently of typing.
    If the source has any type T, equality holds at that same T. *)
Definition preserves d e z := forall X, read ps d e = Some X ->
  exists Z, read ps d z = Some Z /\
    forall G T, VCtxWF A U G -> VHasType A U G X T -> VIsDefEq A U G X Z T.

Lemma append_args d xs : forall e z, preserves d e z ->
  preserves d (core_apps e xs) (core_apps z xs).
Proof.
  induction xs as [|a xs ih]; intros e z eq; [assumption|].
  apply ih. intros X h. cbn [read] in h.
  destruct (read ps d e) as [F|] eqn:f, (read ps d a) as [P|] eqn:p;
    try discriminate. injection h as <-.
  destruct (eq _ f) as [Z [q step]]. exists (VApp Z P).
  split; [cbn [read]; now rewrite q,p|].
  intros G T ctx ty. destruct (VHasType_app_inv wf ctx ty) as (B & C & fn & arg).
  exact (VIsDefEq_trans_l wf (safe state) ctx ty (VDF_appDF (step _ _ ctx fn) arg)).
Qed.

Theorem jump_equal d e z : jump ds ps e z -> preserves d e z.
Proof.
  intros [n us xs b h]. apply append_args.
  destruct (delta formed state h) as (ty & C & B & T & _ & c & v & _ & eq).
  intros X x. rewrite (deepen (Nat.le_0_l d) c) in x. injection x as <-.
  exists B. split; [exact (deepen (Nat.le_0_l d) v)|].
  intros G S ctx t. exact (VIsDefEq_trans_l wf (safe state) ctx t (eq G)).
Qed.

Lemma raw_equal d e z : VRTClosure raw e z -> preserves d e z.
Proof.
  intros path X h.
  destruct (@raw_reads ps d A U [] vpat_empty e z path X h) as [Z [r _]].
  exists Z. split; [assumption|]. intros G T ctx ty.
  destruct (@raw_reads ps d A U G vpat_empty e z path X h) as [Y [s red]].
  rewrite r in s. injection s as <-. exact (safe_wh_star wf (safe state) ctx red ty).
Qed.

Lemma compose d e h z : preserves d e h -> preserves d h z -> preserves d e z.
Proof.
  intros left right X x. destruct (left X x) as [H [h' a]].
  destruct (right H h') as [Z [z' b]]. exists Z. split; [exact z'|].
  intros G T ctx ty. pose proof (a _ _ ctx ty) as eh.
  exact (VDF_trans eh (b _ _ ctx (VIsDefEq_refl_r eh))).
Qed.

Theorem route_equal d e y r : route ds ps e y r -> preserves d e y.
Proof.
  induction 1 as [e n bi B b path|e h z y r path next _ _ ih].
  - exact (raw_equal (d:=d) path).
  - exact (compose (raw_equal (d:=d) path) (compose (jump_equal (d:=d) next) ih)).
Qed.
End Certified.

Print Assumptions append_args.
Print Assumptions jump_equal.
Print Assumptions raw_equal.
Print Assumptions compose.
Print Assumptions route_equal.
