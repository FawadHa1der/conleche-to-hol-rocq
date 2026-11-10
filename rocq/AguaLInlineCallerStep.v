(** Structural caller simulation for the actual inliner, with recursive
    function and loop executions exposed for the outer fuel induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLInlineBounds AguaLInlineLowerState AguaLInlineRef AguaLInlineAtomic
  AguaLInlineBody AguaLInlineCall AguaLInlineCallRef AguaLInlinePass.
Import ListNotations AguaL AguaLInlineBounds AguaLInlineLowerState AguaLInlineRef AguaLInlineAtomic
  AguaLInlineBody AguaLInlineCall AguaLInlineCallRef AguaLInlinePass.
Set Implicit Arguments.
Module AguaLInlineCallerStep.
Definition EnvironmentSound env p := forall f fd,env f=Some fd -> lookup p f=Some fd.
Definition LoopRef env p q n := forall c a o,condBound c<=o -> stmtBound a<=o -> forall s t, Below o s t ->
  Ref (fun _=>Below o) (exec p (Datatypes.S n) (While c a) s) (exec q n (While c (inlineStmt env o a)) t).
Theorem caller_step_ref env p q n : EnvironmentSound env p -> LoopRef env p q n -> (forall f,CallRel p q n f) ->
  forall c o s t,stmtBound c<=o -> Below o s t ->
  Ref (fun _=>Below o) (step p (exec p (Datatypes.S n)) c s) (step q (exec q n) (inlineStmt env o c) t).
Proof.
  intros Env Loops Calls; induction c as [|x e|a i e|a i e|a IHa b IHb|condition a IHa b IHb|condition a IHa| |es|xs f args|e|g e|
    a u i e|d di a si count|d di a si count|x a i e classes|a u i e]; intros o s t Bound Rel;
    try (apply ref_related; eapply atomic_step_below; [reflexivity|exact Bound|exact Rel]); cbn [stmtBound] in Bound.
  - cbn [inlineStmt step]; eapply ref_bind; [apply IHa; [lia|exact Rel]|].
    intros r u v Post; destruct r; [apply IHb; [lia|exact Post]|apply ref_ok; exact Post|apply ref_ok; exact Post].
  - cbn [inlineStmt step]; rewrite (@cond_below_correct condition o s t ltac:(lia) Rel).
    destruct (evalC condition s) as [v|err]; cbn [bind]; [destruct v|apply ref_error].
    + apply IHa; [lia|exact Rel].
    + apply IHb; [lia|exact Rel].
  - cbn [inlineStmt step]; rewrite (@cond_below_correct condition o s t ltac:(lia) Rel).
    destruct (evalC condition s) as [v|err]; cbn [bind]; [destruct v|apply ref_error].
    + eapply ref_bind; [apply IHa; [lia|exact Rel]|].
      intros r u v Post; destruct r.
      * apply Loops; [lia|lia|exact Post].
      * apply ref_ok; exact Post.
      * apply ref_ok; exact Post.
    + apply ref_ok; exact Rel.
  - cbn [inlineStmt]; destruct (env f) as [fd|] eqn:Selected.
    + destruct (inlineBody o fd xs args) as [code|] eqn:Code.
      * rewrite (@source_inline_call_step p (Datatypes.S n) f fd xs args s (Env _ _ Selected)).
        apply ref_related; change (AguaLInlineCallerPost.AguaLInlineCallerPost.CallerRelated o
          (sourceInlineCall p (Datatypes.S n) fd xs args s) (exec q (Datatypes.S n) code t)).
        apply inline_body_correct; [lia|lia|exact Code|exact Rel].
      * apply ordinary_call_ref; [apply Calls|lia|exact Rel].
    + apply ordinary_call_ref; [apply Calls|lia|exact Rel].
Qed.
Print Assumptions caller_step_ref.
End AguaLInlineCallerStep.
