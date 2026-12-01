(** Literal peekDone and tryTake control over the common caller scheduler.
    Invocation, interleaved execution, and consumption of the actual reply
    are separate steps. Missing array entries return None/false. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFineRecordAction SourcePromiseRecordInvocation SourceParallelInstallBody
 SourcePromiseForeignScheduler
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceInstallCallerControl SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseRecordCall.
Module K:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module R:=SourcePromiseFineRecordAction.
Module B:=SourceParallelInstallBody.
Module P:=SourceTypedRefProtocol.
Inductive Command:=Peek|Take.
Inductive Result:=Peeked(packet:option B.Packet)|Taken(answer:bool).
Definition action command owner:=match command with Peek=>R.Read owner|Take=>R.Claim owner end.
Definition absent command:=match command with Peek=>Peeked None|Take=>Taken false end.
Inductive Control:=Begin(command:Command)|Waiting(command:Command)|Done(result:Result).
Record State:=state{machine:K.State;control:Control}.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Inductive Step:State->State->Prop:=
 |missing:forall s command,nth_error(S.records(K.shared s))key=None->
   Step(state s(Begin command))(state s(Done(absent command)))
 |invoke:forall s command cell next event scheduler,
   K.pending s owner=None->nth_error(S.records(K.shared s))key=Some cell->
   R.run(action command owner)cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body(K.shared s)))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records(K.shared s))key next->
   Step(state s(Begin command))
    (state(K.recorded s(action command owner)scheduler(SourceInstallCallerControl.replace(K.pending s)owner(Some key)))(Waiting command))
 |interleave:forall s out command,K.Step mode fuel pins ds hash parts base gate jobs s out->
   K.pending s owner=Some key->K.pending out owner=Some key->
   (K.shared out=K.shared s \/ SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs owner(K.shared s)(K.shared out))->
   Step(state s(Waiting command))(state out(Waiting command))
 |peek_returned:forall s cell value,K.pending s owner=Some key->nth_error(S.records(K.shared s))key=Some cell->
   P.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=P.Returned(inl value)->
   Step(state s(Waiting Peek))(state(K.resumed s owner)(Done(Peeked(SourceInstallRecordState.peek B.Packet value))))
 |take_returned:forall s cell answer,K.pending s owner=Some key->nth_error(S.records(K.shared s))key=Some cell->
   P.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=P.Returned(inr answer)->
   Step(state s(Waiting Take))(state(K.resumed s owner)(Done(Taken answer))).
Theorem projected before after:Step before after->
 machine after=machine before \/ K.Step mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;destruct Run as[s command Missing|s command cell next event scheduler Free At Call Physical Records|
 s out command Actual Before After Foreign|s cell value Pending At Reply|s cell answer Pending At Reply].
 - left;reflexivity.
 - right;eapply K.invoke;[destruct command;reflexivity|exact Free|exact At|destruct command;exact I|exact Call|exact Physical|exact Records].
 - right;exact Actual.
 - right;eapply K.returned;[exact Pending|exact At|exact Reply].
 - right;eapply K.returned;[exact Pending|exact At|exact Reply].
Qed.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem actual before after:Runs before after->K.Runs mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH].
 - constructor.
 - destruct(projected s mid First)as[Same|Actual].
   + rewrite<-Same;exact IH.
   + eapply K.more;[exact Actual|exact IH].
Qed.
Definition PacketReply s:=match control s with
 |Done(Peeked(Some packet))=>exists cell,nth_error(S.records(K.shared(machine s)))key=Some cell /\
   P.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=
    P.Returned(inl(SourceInstallRecordState.Done B.Packet packet))
 |_=>True end.
Theorem returned_step before after:Step before after->PacketReply before->PacketReply after.
Proof.
 intro Run;destruct Run as[s command Missing|s command cell next event scheduler Free At Call Physical Records|
 s out command Actual Before After Foreign|s cell value Pending At Reply|s cell answer Pending At Reply];intro Prior;try exact I.
 - destruct command;exact I.
 - destruct value;try exact I;exists cell;split;[exact At|exact Reply].
Qed.
Theorem returned_history before after:Runs before after->PacketReply before->PacketReply after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply returned_step;eassumption]. Qed.
Theorem peek_reply before after packet:Runs(state before(Begin Peek))(state after(Done(Peeked(Some packet))))->
 exists cell,nth_error(S.records(K.shared after))key=Some cell /\
 P.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=P.Returned(inl(SourceInstallRecordState.Done B.Packet packet)).
Proof. intro Run;exact(returned_history _ _ Run I). Qed.
End Program.
End SourcePromiseRecordCall.
