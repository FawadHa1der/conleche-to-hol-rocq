(** Family cancellation and typed iota on every certified chunk stream
    containing the generated Direct recursor. Neither the indices nor
    the telescope are subject to a purity or comparison condition. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota IndexedDecl IndexedHistory
  PrefixMatchRead PrefixMatchReplay PrefixMatch PrefixMatchBridge PrefixMatchInst
  PrefixMatchAlias PrefixMatchStream PrefixMatchDelta CallReader ArrowReader
  RunHeadDelta ConvertSweep TypedIota TypedIotaExact OpenIotaHistory TypedIotaBridge
  FamilyHead FamilySchedule FamilyBlocks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Step.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E) (hit:entries ds Direct).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inject := safe state.

Theorem cancel : rigid E B.
Proof.
  pose proof (history_ready formed (parsed state) (history state)) as st.
  exact (proj2 (saved st (locate formed (parsed state) (proj1 (lookup (proj1 hit)))))).
Qed.

Theorem unrestricted : invariant E (fun _ => True).
Proof.
  pose proof (recorded formed state hit) as info.
  constructor; [exact wf|exact inject|exact info|].
  intros W G P Q ctx _ _ _ p q eq.
  pose proof (VIsDefEqU_of_l wf inject ctx eq (VHasType_app (tb (proj1 info) _) p)) as same.
  exact (VIsDefEqU_of_l wf inject ctx (cancel ctx same) p).
Qed.

Theorem computes W G v M m i p T : VCtxWF E W G ->
  VHasType E W G (direct v M m i (VApp C p)) T ->
  VIsDefEq E W G i p prop /\
  VIsDefEq E W G (direct v M m i (VApp C p)) (VApp m p) T.
Proof.
  intros ctx ty. refine (OpenIotaHistory.computes unrestricted ctx _ I I ty).
  apply Forall_forall. auto.
Qed.

Lemma at_field d u M m i t P :
  @preserves E ps d t (major P) ->
  @preserves E ps d (redex u M m i t) (EApp m P).
Proof.
  intros reached X h.
  cbn [redex ExecutableIota.call ExecutableIota.start Singleton.argument Singleton.indexed read arguments] in h.
  destruct (vlevel_of_level ps u) as [v|], (read ps d M) as [F|];try discriminate.
  destruct (read ps d m) as [f|] eqn:a, (read ps d i) as [I'|] eqn:b,
    (read ps d t) as [Y|] eqn:t';try discriminate.
  injection h as <-. destruct (reached _ t') as [Z [z step]].
  cbn [major read arguments] in z. destruct (read ps d P) as [R|] eqn:p; [|discriminate].
  injection z as <-. exists (VApp f R). split;[cbn [read];now rewrite a,p|].
  intros G T ctx ty.
  destruct (VHasType_app_inv wf ctx ty) as (A & B & op & arg).
  pose proof (VDF_appDF op (step G A ctx arg)) as major_eq.
  pose proof (VIsDefEqU_of_l wf inject ctx (ex_intro _ _ major_eq) ty) as call_eq.
  exact (VDF_trans call_eq (proj2 (computes ctx (VIsDefEq_refl_r call_eq)))).
Qed.

Theorem tail d u M m i t P xs :
  @preserves E ps d t (major P) ->
  @preserves E ps d (core_apps (redex u M m i t) xs) (core_apps (EApp m P) xs).
Proof.
  intro path. exact (@append_args ds tr E ps state d xs _ _ (@at_field d u M m i t P path)).
Qed.

Theorem dispatch_typed d u M m i P xs :
  (forall n cheap g, check_levels ps [u] = Accept tt ->
    whnf_core_method (checker (3+n) ds ps) cheap g (core_apps (redex u M m i (major P)) xs) =
    whnf_core_method (checker (1+n) ds ps) cheap g (core_apps (EApp m P) xs)) /\
  @preserves E ps d (core_apps (redex u M m i (major P)) xs) (core_apps (EApp m P) xs).
Proof.
  split.
  - intros n cheap g check.
    exact (@core_iota ds Direct ps n cheap g u M m i P xs hit check).
  - apply tail. intros X r. exists X. auto.
Qed.
End Step.

Print Assumptions cancel.
Print Assumptions unrestricted.
Print Assumptions computes.
Print Assumptions at_field.
Print Assumptions tail.
Print Assumptions dispatch_typed.
