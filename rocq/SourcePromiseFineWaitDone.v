(** Finite literal waitDone execution includes any number of actual
    sleep/reacquire iterations. Intervening shared effects must execute;
    no fairness or eventual returning read is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitPrelude SourceParallelWaitIteration
 SourceParallelWaitMutex SourcePromiseFineSchedulerExecution SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourcePromiseFineWaitDone.
Module B:=SourceParallelInstallBody.
Module S:=SourcePromiseFineSchedulerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Loop(who key started:nat):B.State->SourceTypedRefProtocol.SourceTypedRefProtocol.State(list nat)unit->
 B.State->SourceTypedRefProtocol.SourceTypedRefProtocol.State(list nat)unit->B.Packet->Prop:=
 |returned:forall s counters time out countersAfter packet,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s counters started time out countersAfter
 (SourceParallelWaitIteration.Returned packet)->Loop who key started s counters out countersAfter packet
 |slept:forall s counters time sleeping countersMid before visits awakened locked out countersAfter packet,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s counters started time sleeping countersMid SourceParallelWaitIteration.Sleeping->
 S.body before=sleeping->S.Trace mode fuel pins ds hash parts base gate jobs before visits awakened->
 SourceSchedulerMutex.acquire who(B.mutex(S.body awakened))=Some(B.mutex locked)->
 SourceParallelWaitMutex.Frame(S.body awakened)locked->
 Loop who key started locked countersMid out countersAfter packet->Loop who key started s counters out countersAfter packet.
Theorem last who key started s counters out countersAfter packet:Loop who key started s counters out countersAfter packet->
 exists checked previous time,SourceParallelWaitIteration.Call ds hash base gate jobs who key checked previous started time out countersAfter
 (SourceParallelWaitIteration.Returned packet).
Proof. intro Run;induction Run;[eexists;eexists;eexists;exact H|exact IHRun]. Qed.
Inductive Call(who key:nat):B.State->SourceTypedRefProtocol.SourceTypedRefProtocol.State(list nat)unit->
 B.State->SourceTypedRefProtocol.SourceTypedRefProtocol.State(list nat)unit->option B.Packet->Prop:=
 |immediate:forall s counters time out packet,
 SourceParallelWaitPrelude.Call ds hash base gate jobs who key s time out(SourceParallelWaitPrelude.Returned packet)->
 Call who key s counters out counters packet
 |waiting:forall s counters time entered started out countersAfter packet,
 SourceParallelWaitPrelude.Call ds hash base gate jobs who key s time entered(SourceParallelWaitPrelude.Locked started)->
 Loop who key started entered counters out countersAfter packet->Call who key s counters out countersAfter(Some packet).
End Program.
End SourcePromiseFineWaitDone.
