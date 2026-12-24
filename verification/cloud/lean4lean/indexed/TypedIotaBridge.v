(** Recover a generated recursor from actual entries in any certified
    stream. Check the index and field via bounded comparison. All typing
    hypotheses below concern only the source, even when trailing
    arguments are present. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota IndexedDecl IndexedHistory
  PrefixMatchRead PrefixMatchReplay PrefixMatch PrefixMatchBridge PrefixMatchInst
  PrefixMatchAlias PrefixMatchStream PrefixMatchDelta CallReader ArrowReader
  RunHeadDelta ConvertSweep TypedIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition generated := VDInduct (decl false 1 (VLParam 0)).

Lemma locate ds : chunks ds -> forall tr, scan ds = Some tr ->
  In (recAt Direct true) ds -> In generated tr.
Proof.
  induction 1 as [|f ds h ih|ds s n ps ty e h ih]; intros tr ok m; [contradiction| |].
  - rewrite block_read in ok. destruct (scan ds) as [ts|]; [|discriminate].
    injection ok as <-. apply in_app_iff in m. destruct m as [p|p].
    + left. destruct f as [[]|];try reflexivity;
        repeat (destruct p as [p|p];[discriminate|]);contradiction.
    + right. exact (ih _ eq_refl p).
  - assert (kind : width (entry s n ps ty e) = plain) by (destruct s;reflexivity).
    cbn [scan] in ok. rewrite kind in ok.
    destruct (read_plain (entry s n ps ty e)); [|discriminate].
    destruct (scan ds) as [ts|];[|discriminate]. injection ok as <-.
    destruct m as [bad|p]; [destruct s;discriminate|].
    right. exact (ih _ eq_refl p).
Qed.

Lemma recorded ds tr E : chunks ds -> certified ds tr E -> entries ds Direct -> have E.
Proof.
  intros formed state [look _].
  pose proof (locate formed (parsed state) (proj1 (lookup look))) as m.
  destruct (effects (reconstruct (history state))) as [cons eq].
  split;[constructor|split].
  - apply (proj2 (cons (Build_VConstVal bSig nameB))).
    apply in_flat_map. exists generated. split; [assumption|now left].
  - apply (proj2 (cons (Build_VConstVal (cSig false) nameC))).
    apply in_flat_map. exists generated. split; [assumption|right;now left].
  - apply (proj2 (cons (Build_VConstVal (fSig false 1 (VLParam 0)) nameF))).
    apply in_flat_map. exists generated. split; [assumption|right;right;now left].
  - apply (proj2 (eq _)). apply in_flat_map. exists generated. split;[assumption|now left].
Qed.

Definition redex u M m i t := ExecutableIota.call Direct [u] M m i t.
Definition major P := EApp Singleton.C P.

Section Step.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E) (hit:entries ds Direct).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma at_index d u M m i t :
  @preserves E ps d (redex u M m i t) (EApp m i).
Proof.
  intros X h. cbn [redex ExecutableIota.call ExecutableIota.start argument indexed read arguments] in h.
  destruct (vlevel_of_level ps u), (read ps d M);try discriminate.
  destruct (read ps d m) eqn:a, (read ps d i) eqn:b, (read ps d t);try discriminate.
  injection h as <-. eexists. split;[cbn [read];now rewrite a,b|].
  intros G T ctx ty. exact (supplied wf inj (recorded formed state hit) ctx ty).
Qed.

Lemma at_field d u M m i t P k :
  @preserves E ps d t (major P) ->
  meet k ds ps i P = true ->
  @preserves E ps d (redex u M m i t) (EApp m P).
Proof.
  intros reached ok X h.
  cbn [redex ExecutableIota.call ExecutableIota.start argument indexed read arguments] in h.
  destruct (vlevel_of_level ps u) as [v|], (read ps d M) as [F|];try discriminate.
  destruct (read ps d m) as [f|] eqn:a, (read ps d i) as [I'|] eqn:b,
    (read ps d t) as [Y|] eqn:t';try discriminate.
  injection h as <-. destruct (reached _ t') as [Z [z step]].
  cbn [major read arguments] in z. destruct (read ps d P) as [R|] eqn:p; [|discriminate].
  injection z as <-. exists (VApp f R). split;[cbn [read];now rewrite a,p|].
  intros G T ctx ty.
  destruct (VHasType_app_inv wf ctx ty) as (A & B & op & arg).
  destruct (VHasType_app_inv wf ctx (VIsDefEq_refl_r (step G A ctx arg)))
    as (S & _ & _ & typeP).
  destruct (VHasType_app_inv wf ctx op) as (W & _ & _ & typeI).
  pose proof (compare_sound formed state ctx b p typeI typeP ok) as eq.
  exact (field wf inj (recorded formed state hit) ctx ty (ex_intro _ _ eq)).
Qed.

Theorem tail d u M m i t P xs k :
  @preserves E ps d t (major P) -> meet k ds ps i P = true ->
  @preserves E ps d (core_apps (redex u M m i t) xs) (core_apps (EApp m P) xs).
Proof.
  intros path test. exact (@append_args ds tr E ps state d xs _ _ (@at_field d u M m i t P k path test)).
Qed.

Theorem dispatch_typed d u M m i P xs k : meet k ds ps i P = true ->
  (forall n cheap g, check_levels ps [u] = Accept tt ->
    whnf_core_method (checker (3+n) ds ps) cheap g (core_apps (redex u M m i (major P)) xs) =
    whnf_core_method (checker (1+n) ds ps) cheap g (core_apps (EApp m P) xs)) /\
  @preserves E ps d (core_apps (redex u M m i (major P)) xs) (core_apps (EApp m P) xs).
Proof.
  intro ok. split.
  - intros n cheap g check.
    exact (@core_iota ds Direct ps n cheap g u M m i P xs hit check).
  - apply (tail (k:=k));[|exact ok]. intros X r. exists X. auto.
Qed.
End Step.

Print Assumptions locate.
Print Assumptions recorded.
Print Assumptions at_index.
Print Assumptions at_field.
Print Assumptions tail.
Print Assumptions dispatch_typed.
