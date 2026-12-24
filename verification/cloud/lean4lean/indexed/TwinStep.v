(** Dispatch of the generated dual recursor in an arbitrary certified
    history. An independently computed major may change its universe
    syntax, and a constructor can be returned by either recursor. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import CallReader RunHeadDelta PrefixMatch PrefixMatchBridge
  PrefixMatchStream LimitDecl LimitTelescope LimitDependent LimitGate TwinTyped TwinHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition call v M l r i t :=
  EApp (EApp (EApp (EApp (EApp (EConst nameF [v]) M) l) r) i) t.
Definition ctor b w := EConst (side b nameL nameR) [w].

Section Dual.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E) (hit:find_decl nameF ds = Some small).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Theorem computes W G v M l r i b w A :
  VCtxWF E W G -> VHasType E W G (spine v M l r i (leaf b w)) A ->
  vlevel_equiv v w /\ VIsDefEqU E W G i (tag b v) /\
  VIsDefEq E W G (spine v M l r i (leaf b w)) (side b l r) A.
Proof.
  intros ctx ty. destruct (recorded formed state hit) as (base & head & _).
  exact (@dispatch E wf inj base head W G ctx v M l r i b w A (@cancel ds tr E formed state hit v)
    (fun x y eq => proj1 (across formed state hit ctx eq)) ty).
Qed.

Theorem step d u M l r i t b w :
  @preserves E ps d t (ctor b w) ->
  @preserves E ps d (call u M l r i t) (side b l r).
Proof.
  intros reached X h. cbn [call read arguments] in h.
  destruct (vlevel_of_level ps u) as [v|],(read ps d M) as [D|];try discriminate.
  destruct (read ps d l) as [L'|] eqn:a,(read ps d r) as [R'|] eqn:c,
    (read ps d i) as [I'|], (read ps d t) as [Y|] eqn:rt;try discriminate.
  injection h as <-. destruct (reached _ rt) as [Z [z path]].
  cbn [ctor read arguments] in z. destruct (vlevel_of_level ps w) as [q|];[|discriminate].
  injection z as <-. exists (side b L' R'). split;[destruct b;assumption|].
  intros G T ctx ty.
  destruct (VHasType_app_inv wf ctx ty) as (A & B & op & arg).
  pose proof (VDF_appDF op (path G A ctx arg)) as major.
  pose proof (VIsDefEq_trans_l wf inj ctx ty major) as eq.
  assert (leaf' : VConst (side b nameL nameR) [q] = leaf b q) by (destruct b;reflexivity).
  rewrite leaf' in eq.
  exact (VDF_trans eq (proj2 (proj2 (computes ctx (VIsDefEq_refl_r eq))))).
Qed.

Theorem tail d u M l r i t b w xs :
  @preserves E ps d t (ctor b w) ->
  @preserves E ps d (core_apps (call u M l r i t) xs) (core_apps (side b l r) xs).
Proof.
  intro path. exact (@append_args ds tr E ps state d xs _ _ (@step d u M l r i t b w path)).
Qed.
End Dual.

Print Assumptions computes.
Print Assumptions step.
Print Assumptions tail.
