(** Recursive interpreter refinement for one exact inlining round. The fuel
    induction constructs every loop and callee correspondence; target
    exhaustion remains the explicit upstream refinement boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLInlineBounds AguaLInlineInitialization AguaLInlineRef AguaLInlineCallRef
  AguaLInlinePass AguaLInlineCallerStep AguaLInlineFunctionFacts.
Import ListNotations AguaL AguaLInlineBounds AguaLInlineInitialization AguaLInlineRef AguaLInlineCallRef
  AguaLInlinePass AguaLInlineCallerStep AguaLInlineFunctionFacts.
Set Implicit Arguments.
Module AguaLInlineRoundExec.
Theorem round_exec_ref env p q : EnvironmentSound env p ->
  (forall f,lookup q f=option_map (inlineFunction env) (lookup p f)) ->
  forall n selected,SubEnvironment selected env -> forall c o s t,stmtBound c<=o -> Below o s t ->
  Ref (fun _=>Below o) (exec p (Datatypes.S n) c s) (exec q n (inlineStmt selected o c) t).
Proof.
  intros Env Lookup; induction n as [|n IH]; intros selected Sub c o s t Bound Rel; [exact I|].
  cbn [exec]; eapply caller_step_ref; [| | |exact Bound|exact Rel].
  - intros f fd Selected; apply Env,Sub; exact Selected.
  - intros condition a offset CondBound BodyBound u v Frame.
    change (Ref (fun _=>Below offset) (exec p (Datatypes.S n) (While condition a) u)
      (exec q n (inlineStmt selected offset (While condition a)) v)).
    apply IH; [exact Sub|cbn [stmtBound]; lia|exact Frame].
  - intro f; unfold CallRel; destruct (lookup p f) as [fd|] eqn:Source.
    + exists (inlineFunction env fd); split; [rewrite Lookup,Source; reflexivity|].
      split; [apply inline_function_arity|]. intro st.
      destruct (inline_function_body env fd) as [choice [offset [Subset [LocalBound [Body Arity]]]]].
      rewrite Body; eapply ref_weaken with (Q:=fun _=>Below offset).
      * intros r u v Post; symmetry; exact (proj1 Post).
      * apply IH; [exact Subset|exact LocalBound|apply below_self].
    + rewrite Lookup,Source; reflexivity.
Qed.
Print Assumptions round_exec_ref.
End AguaLInlineRoundExec.
