(** The closed test also violates the exact LeanPort method contracts,
    with the syntactic environment bridge and structural record present.
    The statement of infer_sound, which requires the methods, is intact. *)
From Cancel Require Export ClosedInput BadHeader.
From LeanPort Require Import Syntax Checker Declarations EnvDeclTheory InferSoundness.
From Joint Require Import PrefixMatchBridge.
From Reach Require Oracle Probe Infer Read Header.
From FibreCheck Require Origin.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition methods := checker 24 Reorder.base [].

Lemma bridge : KernelEnvSyntacticBridge Reorder.base Reorder.T.
Proof.
  exact (Oracle.bridge (proj1 (proj2 (recover (Reorder.cert filled_certificate))))
    (VEnvDeclsWF_to_VEnvWF Reorder.history)).
Qed.

Lemma replies :
  whnf_method methods empty_context ClosedInput.ty = Accept (ESort Probe.two) /\
  defeq_method methods empty_context ClosedInput.ty (ESort Probe.two) = Accept true /\
  eager_defeq_method methods empty_context ClosedInput.ty (ESort Probe.two) = Accept true.
Proof. repeat split; reflexivity. Qed.

Theorem whnf_fails : ~WhnfSound Reorder.T [] (whnf_method methods).
Proof.
  intro ok.
  assert (t : trE [] ClosedInput.ty = Some (Read.observe major)) by reflexivity.
  destruct (ok empty_context [] _ _ _ _ (TrBCtx_nil []) I (proj1 replies) t type_formed)
    as (Q&r&eq).
  change (Some (VSort Read.u2) = Some Q) in r. injection r as <-.
  apply (@ClosedInput.stuck 0 Read.u2). eexists. exact eq.
Qed.

Lemma defeq_fails (op : Syntax.context -> expr -> expr -> Syntax.result bool) :
  op empty_context ClosedInput.ty (ESort Probe.two) = Accept true ->
  ~DefEqTypesSound Reorder.T [] op.
Proof.
  intros run ok.
  destruct (ok empty_context [] ClosedInput.ty (ESort Probe.two) (Read.observe major)
    (VSort Read.u2) (TrBCtx_nil []) I run eq_refl eq_refl
    (ex_intro _ Read.u3 type_formed) (ex_intro _ Read.u3 (VHasType_sort Reorder.T 0 [] Read.u2 I)))
    as [u eq].
  exact (ClosedInput.stuck (ex_intro _ _ eq)).
Qed.

Theorem all_three :
  Origin.reachable Reorder.base /\ certified Reorder.base Reorder.trace Reorder.T /\
  KernelEnvSyntacticBridge Reorder.base Reorder.T /\
  ~WhnfSound Reorder.T [] (whnf_method methods) /\
  ~DefEqTypesSound Reorder.T [] (defeq_method methods) /\
  ~DefEqTypesSound Reorder.T [] (eager_defeq_method methods) /\
  ~CheckerMethodsSound Reorder.base Reorder.T [].
Proof.
  exact (conj Reorder.loaded (conj (Reorder.cert filled_certificate) (conj bridge
    (conj whnf_fails (conj (@defeq_fails _ (proj1 (proj2 replies)))
      (conj (@defeq_fails _ (proj2 (proj2 replies)))
        (fun ok : CheckerMethodsSound Reorder.base Reorder.T [] => whnf_fails (ms_whnf (ok 24))))))))).
Qed.

Theorem inner : ~MethodsSound Reorder.T [] (checker 11 Reorder.base []).
Proof.
  intro ok.
  destruct (@infer_step_sound Reorder.base Reorder.T [] (checker 11 Reorder.base []) 11
    bridge ok Header.type1 empty_context [] Infer.reply Header.ty (TrBCtx_nil []) I
    eq_refl (proj1 (proj2 Infer.concrete))) as (T&tr&h).
  rewrite (proj2 (proj2 Infer.concrete)) in tr. injection tr as <-.
  apply (@BadHeader.invalid 0). exists (VLIMax Read.u1 (VLIMax Read.u3 Read.u2)). exact h.
Qed.

Print Assumptions bridge.
Print Assumptions replies.
Print Assumptions whnf_fails.
Print Assumptions defeq_fails.
Print Assumptions all_three.
Print Assumptions inner.
