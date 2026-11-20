(** Catch and non-exit invariants for typed source programs.  Coinduction
    covers unbounded streaming; the observable execution remains finite. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceProcessEffects SourceProcessTraceFacts SourceIOEffects SourceIOTraceFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceIOControl.
Theorem catch_normal A(p:Program A)(handler:Text->Program A)trace value:
 Runs p trace(Normal value)->Runs(catch p handler)trace(Normal value).
Proof.
 intro Run;remember(Normal value)as outcome eqn:Equal;revert value Equal.
 induction Run;intros returned Equal;inversion Equal;subst;rewrite catch_unfold;constructor;eauto.
Qed.
Theorem catch_fault A(p:Program A)(handler:Text->Program A)before error after out:
 Runs p before(Fault error)->Runs(handler error)after out->Runs(catch p handler)(before++after)out.
Proof.
 intro Run;remember(Fault error)as outcome eqn:Equal;revert error Equal.
 induction Run;intros thrown Equal Next;inversion Equal;subst;rewrite catch_unfold;cbn[app];[exact Next|constructor;eauto].
Qed.
Theorem catch_exit A(p:Program A)(handler:Text->Program A)trace code:
 Runs p trace(Halted code)->Runs(catch p handler)trace(Halted code).
Proof.
 intro Run;remember(Halted code)as outcome eqn:Equal;revert code Equal.
 induction Run;intros exited Equal;inversion Equal;subst;rewrite catch_unfold;constructor;eauto.
Qed.
Theorem no_exit_bind A B:forall(p:Program A)(next:A->Program B),
 NoExit p->(forall value,NoExit(next value))->NoExit(bind p next).
Proof.
 cofix IH;intros p next Good Continuation;destruct Good;rewrite bind_unfold.
 - apply Continuation.
 - constructor.
 - constructor.
 - constructor;intro reply;apply IH;[apply H|exact Continuation].
Qed.
Theorem no_exit_catch A:forall(p:Program A)(handler:Text->Program A),
 NoExit p->(forall error,NoExit(handler error))->NoExit(catch p handler).
Proof.
 cofix IH;intros p handler Good Handler;destruct Good;rewrite catch_unfold.
 - constructor.
 - apply Handler.
 - constructor.
 - constructor;intro reply;apply IH;[apply H|exact Handler].
Qed.
Theorem no_exit_request k(op:Op k):NoExit(request op).
Proof. constructor;intros[error|value];constructor. Qed.
Theorem no_exit_embed A(p:SourceProcessEffects.Program A):
 SourceProcessTraceFacts.NoExit p->NoExit(embed p).
Proof.
 induction p;cbn[SourceProcessTraceFacts.NoExit embed];intro Good;try contradiction;constructor.
 intro reply;apply H;apply Good.
Qed.
End SourceIOControl.
Print Assumptions SourceIOControl.no_exit_bind.
Print Assumptions SourceIOControl.no_exit_catch.
Print Assumptions SourceIOControl.no_exit_embed.
