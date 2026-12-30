(** A single readable ordinary admission follows from the pinned
    checker contracts. Only the row's own parameters and two adjacent
    fuel levels matter. The hypotheses concern the predecessor. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory InferSoundness.
From Joint Require Import Generated CallReader LimitGate PrefixMatchRead.
From Grove Require SelectorLocal.
From Reach Require Oracle.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Separate extraction of the successful checks from the reader.
    In particular, a primitive classification does not remove the
    header or body checks. *)
Lemma checks f env r d : admit f env r = Accept (d::env) ->
  check_header f env (decl_name d) (decl_params d) (decl_type d) = Accept tt /\
  forall e, decl_value d = Some e ->
    check f env (decl_params d) empty_context e (decl_type d) = Accept tt.
Proof.
  destruct r as [n ps ty unsafe|h n ps ty e safety|n ps ty e|n ps ty e unsafe|];
    cbn [admit]; try discriminate.
  - destruct unsafe; [discriminate|]. destruct (name_mem _ _); [discriminate|].
    unfold checked_constant. intro go. apply accepted_bind in go as ([]&ok&go).
    injection go as <-. split; [exact ok|intros; discriminate].
  - destruct safety; try discriminate. intro go.
    apply accepted_bind in go as ([]&ok&go). apply accepted_bind in go as ([]&_&go).
    apply accepted_bind in go as ([]&body&go). apply accepted_bind in go as (p&_&go).
    injection go as <-. split; [exact ok|]. intros a ea. injection ea as <-. exact body.
  - destruct (name_mem _ _); [discriminate|]. intro go.
    apply accepted_bind in go as ([]&_&go). apply accepted_bind in go as ([]&_&go).
    unfold checked_constant in go. apply accepted_bind in go as ([]&ok&go).
    apply accepted_bind in go as ([]&body&go). destruct (scoped 0 e); [|discriminate].
    injection go as <-. split; [exact ok|]. intros a ea. injection ea as <-. exact body.
  - destruct unsafe; [discriminate|]. destruct (name_mem _ _); [discriminate|].
    unfold checked_constant. intro go. apply accepted_bind in go as ([]&ok&go).
    apply accepted_bind in go as ([]&body&go). destruct (scoped 0 e); [|discriminate].
    injection go as <-. split; [exact ok|]. intros a ea. injection ea as <-. exact body.
Qed.

Section Contracts.
Context {f:nat} {env:environment} {E:VEnv} {ps:list name}
  (bridge:KernelEnvSyntacticBridge env E)
  (inner:MethodsSound E ps (checker (Nat.pred f) env ps))
  (outer:MethodsSound E ps (checker f env ps)).

Lemma infer_at e x t :
  infer f env ps empty_context e = Accept t -> read ps 0 e = Some x ->
  exists T, trE ps t = Some T /\ VHasType E (length ps) [] x T.
Proof.
  intros run rd. destruct f as [|k]; [discriminate|].
  exact (@infer_step_sound env E ps (checker k env ps) k bridge inner
    e empty_context [] t x (TrBCtx_nil ps) I run (Oracle.translate rd)).
Qed.

Lemma header n ty T : check_header f env n ps ty = Accept tt ->
  read ps 0 ty = Some T -> VConstantWF E (Build_VConstant (length ps) T).
Proof.
  unfold check_header. destruct (find_decl n env); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
  intros go rd. apply accepted_bind in go as (t&inf&go).
  apply accepted_bind in go as (y&wh&go). destruct y; try discriminate.
  assert (red : whnf_method (checker f env ps) empty_context t = Accept (ESort l)).
  { unfold whnf in wh. destruct f; [discriminate|].
    destruct (core_supported env t); [exact wh|discriminate]. }
  destruct (infer_at inf rd) as (A&tr&h).
  destruct (@whnf_retype env E ps (checker f env ps) bridge outer
    empty_context [] T t A (ESort l) (TrBCtx_nil ps) I h tr red) as (B&rb&type).
  cbn [trE] in rb. destruct (vlevel_of_level ps l) as [u|]; [|discriminate].
  injection rb as <-. split; [exists u; exact type|].
  exact (proj1 (VIsDefEq_closedN (VEnvWF_closed (kesb_wf bridge)) type I)).
Qed.

Lemma body e ty X T : check f env ps empty_context e ty = Accept tt ->
  read ps 0 e = Some X -> read ps 0 ty = Some T ->
  VIsType E (length ps) [] T -> VHasType E (length ps) [] X T.
Proof.
  unfold check. intros go rd rt tyT.
  apply accepted_bind in go as (u&_&go). apply accepted_bind in go as (a&inf&go).
  apply accepted_bind in go as ([]&de&go); [|discriminate].
  assert (pos : defeq_method (checker f env ps) empty_context a ty = Accept true).
  { unfold defeq in de. destruct f; [discriminate|].
    destruct (andb _ _); [exact de|discriminate]. }
  destruct (infer_at inf rd) as (A&tr&h).
  destruct (@ms_defeq E ps _ outer empty_context [] a ty A T
    (TrBCtx_nil ps) I pos tr (Oracle.translate rt)
    (VIsDefEq_isType (kesb_wf bridge) (I : VCtxWF E (length ps) []) h) tyT) as [v eq].
  exact (VDF_defeqDF eq h).
Qed.
End Contracts.

Theorem one_at f env r d t E :
  KernelEnvSyntacticBridge env E ->
  MethodsSound E (decl_params d) (checker (Nat.pred f) env (decl_params d)) ->
  MethodsSound E (decl_params d) (checker f env (decl_params d)) ->
  admit f env r = Accept (d::env) ->
  read_plain d = Some t -> SelectorLocal.obligation E t.
Proof.
  intros bridge inner outer go. destruct (checks go) as [head check_value].
  unfold read_plain,signature.
  destruct (read (decl_params d) 0 (decl_type d)) as [T|] eqn:rt; [|discriminate].
  pose proof (header bridge inner outer head rt) as valid.
  destruct (decl_kind_of d), (decl_value d) as [e|]; try discriminate.
  { injection 1 as <-. exact valid. }
  all: destruct (read (decl_params d) 0 e) as [x|] eqn:rd; [|discriminate];
    injection 1 as <-; exact (body bridge inner outer (check_value _ eq_refl) rd rt (proj1 valid)).
Qed.

Theorem one f env r d t E :
  KernelEnvSyntacticBridge env E -> CheckerMethodsSound env E (decl_params d) ->
  admit f env r = Accept (d::env) -> read_plain d = Some t ->
  SelectorLocal.obligation E t.
Proof.
  intros bridge sound. exact (@one_at f env r d t E bridge (sound (Nat.pred f)) (sound f)).
Qed.

Print Assumptions checks.
Print Assumptions infer_at.
Print Assumptions header.
Print Assumptions body.
Print Assumptions one_at.
Print Assumptions one.
