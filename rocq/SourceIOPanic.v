(** A runtime panic is a terminal non-verdict observation.  It propagates
    through IO bind and catch; it is not an IO.Error handled by Main.run.
    Native signal/ABI realization remains a separate refinement boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceProcessEffects SourceProcessRun SourceIOEffects SourceIOTraceFacts SourceIORun SourceIOMain.
Import ListNotations SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceIOPanic.
Inductive Aborts{A}:Program A->Trace->Text->Prop:=
 |Panicked:forall message,Aborts(Panic message)[]message
 |RepliedAbort:forall k(op:Op k)next reply trace message,
   GoodReply op reply->Aborts(next reply)trace message->Aborts(Call op next)(Response op reply::trace)message.
Theorem no_result A message events(out:Outcome A):~Runs(Panic message)events out.
Proof. intro Run;inversion Run. Qed.
Theorem bind_abort A B(p:Program A)(next:A->Program B)events message:
 Aborts p events message->Aborts(bind p next)events message.
Proof. intro Abort;induction Abort;rewrite bind_unfold;constructor;assumption. Qed.
Theorem catch_abort A(p:Program A)(handler:Text->Program A)events message:
 Aborts p events message->Aborts(catch p handler)events message.
Proof. intro Abort;induction Abort;rewrite catch_unfold;constructor;assumption. Qed.
Theorem bind_later_abort A B(p:Program A)(next:A->Program B)before value after message:
 Runs p before(Normal value)->Aborts(next value)after message->Aborts(bind p next)(before++after)message.
Proof.
 intro Run;remember(Normal value)as outcome eqn:Equal;revert value Equal.
 induction Run;intros returned Equal Abort;inversion Equal;subst;rewrite bind_unfold;cbn[app];
 [exact Abort|constructor;[assumption|eapply IHRun;eauto]].
Qed.
Theorem catch_handler_abort A(p:Program A)(handler:Text->Program A)before error after message:
 Runs p before(Fault error)->Aborts(handler error)after message->Aborts(catch p handler)(before++after)message.
Proof.
 intro Run;remember(Fault error)as outcome eqn:Equal;revert error Equal.
 induction Run;intros thrown Equal Abort;inversion Equal;subst;rewrite catch_unfold;cbn[app];
 [exact Abort|constructor;[assumption|eapply IHRun;eauto]].
Qed.
Theorem run_abort body events message:Aborts body events message->
 Aborts(SourceIORun.run body)(SourceIORun.setupTrace++events)message.
Proof.
 intro Abort;unfold SourceIORun.run;eapply bind_later_abort.
 - apply embed_runs;apply SourceProcessRun.setup_succeeds.
 - apply catch_abort;exact Abort.
Qed.
Theorem main_abort body events message:Aborts body events message->
 Aborts(SourceIOMain.main body)
 (Response(UnitOp SourceProcessEffects.MakeDrain)(inr tt)::(SourceIORun.setupTrace++events))message.
Proof.
 intro Abort;constructor;[exact I|apply bind_abort;apply run_abort;exact Abort].
Qed.
End SourceIOPanic.
Print Assumptions SourceIOPanic.bind_abort.
Print Assumptions SourceIOPanic.catch_abort.
Print Assumptions SourceIOPanic.main_abort.
