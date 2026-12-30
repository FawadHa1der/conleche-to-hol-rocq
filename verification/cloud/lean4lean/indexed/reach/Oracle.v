(** Compare with the exact oracle contracts of LeanPort.InferSoundness.
    Every scanner success translates. The environment bridge follows
    from replay and WF, independently of these contracts. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory InferSoundness.
From Joint Require Import CallReader PrefixMatch PrefixMatchInst.
From Reach Require Import Probe Positive Read Focus.
From Reach Require Header.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma translate ps e n X : CallReader.read ps n e = Some X -> trE ps e = Some X.
Proof.
  revert n X. induction e; intros k t h; cbn [read] in h; cbn [trE];
    try discriminate; try exact h.
  { destruct (n <? k); [exact h|discriminate]. }
  all: destruct (read ps k e1) as [a|] eqn:left; [|discriminate];
    match type of h with context [read _ ?d ?child] =>
      destruct (read ps d child) as [val|] eqn:right; [|discriminate] end;
    now rewrite (IHe1 _ _ left),(IHe2 _ _ right).
Qed.

Theorem bridge ds E : corresponds ds E -> VEnvWF E -> KernelEnvSyntacticBridge ds E.
Proof.
  intros rel wf. split; [exact wf|]. intros n d found.
  destruct (venv_constants E n) as [c|] eqn:e.
  - destruct (lookup_type rel found e) as [l r].
    pose proof (translate r) as converted.
    destruct (decl_kind_of d); try exact I; exists c; auto.
  - rewrite (proj2 (all_names rel n) e) in found. discriminate.
Qed.

Theorem exact_bridge : KernelEnvSyntacticBridge base model.
Proof. exact (bridge (proj2 (proj2 (proj2 base_read))) (VEnvDeclsWF_to_VEnvWF history)). Qed.

Definition actual := checker 12 base [].

Lemma replies :
  whnf_method actual Probe.ctx Header.D1 = Accept (ESort two) /\
  defeq_method actual empty_context surface target1 = Accept true /\
  eager_defeq_method actual empty_context surface target1 = Accept true.
Proof. repeat split; reflexivity. Qed.

Theorem whnf_fails : ~WhnfSound model [] (whnf_method actual).
Proof.
  intro ok. destruct inputs as (wg&d&_).
  assert (g : TrBCtx [] (bound_context Probe.ctx) [B]) by (constructor; [reflexivity|constructor]).
  destruct (ok _ _ _ _ _ _ g wg (proj1 replies) (translate (proj1 compare)) d)
    as (Q&r&eq).
  change (Some (VSort u2) = Some Q) in r. injection r as <-.
  apply (@open_failure u2). eexists. exact eq.
Qed.

Lemma defeq_fails (op : Syntax.context -> expr -> expr -> Syntax.result bool) : op empty_context surface target1 = Accept true ->
  ~DefEqTypesSound model [] op.
Proof.
  intros run ok. destruct inputs as (_&_&_&p&q&_).
  destruct (ok empty_context [] surface target1 inferred target (TrBCtx_nil []) I run
    (translate (proj1 (proj2 compare))) (translate (proj1 decoded))
    ltac:(exists (VLIMax u1 u3); exact p) ltac:(exists (VLIMax u1 u3); exact q)) as [u eq].
  exact (closed_failure (ex_intro _ _ eq)).
Qed.

Theorem all_three :
  ~WhnfSound model [] (whnf_method actual) /\
  ~DefEqTypesSound model [] (defeq_method actual) /\
  ~DefEqTypesSound model [] (eager_defeq_method actual).
Proof.
  exact (conj whnf_fails (conj (@defeq_fails (defeq_method actual) (proj1 (proj2 replies)))
    (@defeq_fails (eager_defeq_method actual) (proj2 (proj2 replies))))).
Qed.

Theorem failure : ~CheckerMethodsSound base model [].
Proof. exact (fun ok => whnf_fails (ms_whnf (ok 12))). Qed.

Print Assumptions translate.
Print Assumptions bridge.
Print Assumptions exact_bridge.
Print Assumptions replies.
Print Assumptions whnf_fails.
Print Assumptions defeq_fails.
Print Assumptions all_three.
Print Assumptions failure.
