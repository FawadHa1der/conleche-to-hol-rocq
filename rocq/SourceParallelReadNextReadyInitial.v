(** The initialized common runtime supplies nextReady's entry conditions.
    This discharges caller/counter/cursor availability for its first call;
    correspondence of the enclosing native initialization is separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadNextReadyReturn SourceParallelReadNextReadyCycle
 SourceParallelRuntimeReadMachine SourceParallelCallerMachine SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerCounterArrayCalls SourceSchedulerGlobalReady SourceSchedulerCounterCells
 SourceTypedRefProtocol SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyInitial.
Module C:=SourceParallelCallerMachine.
Module R:=SourceParallelRuntimeReadMachine.
Module N:=SourceSchedulerNextReadyControl.SourceSchedulerNextReadyControl.
Module E:=SourceParallelReadNextReadyReturn.
Theorem counts values owner key cell:
 nth_error(SourceSchedulerCounterArrayCalls.initial values)key=Some cell->
 SourceSchedulerQueueActorReleaseEntry.Available owner cell.
Proof.
 unfold SourceSchedulerCounterArrayCalls.initial;rewrite nth_error_map.
 destruct(nth_error values key)as[value|];[|discriminate].
 intro At;injection At as Cell;subst cell;left;reflexivity.
Qed.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem ready stride programs owner:
 E.Ready T owner 0 0(C.initial T ds hash base gate jobs stride programs).
Proof.
 split;[left;reflexivity|exists None;split;[reflexivity|split;[left;reflexivity|split;[reflexivity|split]]]].
 - split.
   + intros key cell At;apply(counts(SourceSchedulerGlobalReady.values hash base gate ds)owner key cell);exact At.
   + left;reflexivity.
 - reflexivity.
Qed.
Theorem first stride programs owner:exists after events next,
 SourceParallelReadNextReadyCycle.Executed T ds hash base gate jobs owner 0 0
  (C.initial T ds hash base gate jobs stride programs)after events next /\
 (N.phase next=N.Stop->E.Ready T owner(N.lo next)(N.hi next)after).
Proof.
 eapply(E.complete T mode fuel pins ds hash parts base gate jobs stride programs
  [C.initial T ds hash base gate jobs stride programs]owner 0 0(C.initial T ds hash base gate jobs stride programs));
 [constructor|apply ready].
Qed.
End Program.
End SourceParallelReadNextReadyInitial.
Print Assumptions SourceParallelReadNextReadyInitial.ready.
Print Assumptions SourceParallelReadNextReadyInitial.first.
