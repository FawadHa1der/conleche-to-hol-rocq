(** Reference invocation and reply resumption preserve the caller's mutex
    mode. Every retained continuation is checked at the actual reply. *)
From ConLeche Require Import SourceDeferredCallerLockGrammar SourceDeferredCallerProgram
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller.
Unset Implicit Arguments.
Module SourceSchedulerReferenceCallerLockGrammar.
Section Payload.
Context(V:Type)(who:nat).
Theorem read hash base gate ds jobs s out mode:
 SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out->SourceDeferredCallerLockGrammar.Typed mode(SourceSchedulerCountReadCaller.view V s)->SourceDeferredCallerLockGrammar.Typed mode(SourceSchedulerCountReadCaller.view V out).
Proof.
 intro Run;destruct Run;unfold SourceSchedulerCountReadCaller.view;cbn[SourceSchedulerCountReadCaller.control];try rewrite H;intro Before;try exact Before.
 inversion Before;subst;auto.
Qed.
Theorem tree hash base gate ds jobs s out mode:
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->SourceDeferredCallerLockGrammar.Typed mode(SourceSchedulerTreeModifyCaller.view V s)->SourceDeferredCallerLockGrammar.Typed mode(SourceSchedulerTreeModifyCaller.view V out).
Proof.
 intro Run;destruct Run;unfold SourceSchedulerTreeModifyCaller.view;cbn[SourceSchedulerTreeModifyCaller.control];try rewrite H;intro Before;try exact Before;
 inversion Before;subst;auto.
Qed.
Theorem count hash base gate ds jobs s out mode:
 SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out->SourceDeferredCallerLockGrammar.Typed mode(SourceSchedulerCountModifyCaller.view V s)->SourceDeferredCallerLockGrammar.Typed mode(SourceSchedulerCountModifyCaller.view V out).
Proof.
 intro Run;destruct Run;unfold SourceSchedulerCountModifyCaller.view;cbn[SourceSchedulerCountModifyCaller.control];try rewrite H;intro Before;try exact Before.
 destruct op;inversion Before;subst;assumption.
Qed.
End Payload.
End SourceSchedulerReferenceCallerLockGrammar.
Print Assumptions SourceSchedulerReferenceCallerLockGrammar.tree.
