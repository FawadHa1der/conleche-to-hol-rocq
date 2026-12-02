(** The complete source cursor/count branch chooses from the worker's
    actual local bounds. Both local and fresh paths execute in the common
    runtime; fresh saturation advances to the mutex/wait branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelRuntimeCursorLocal SourceParallelRuntimeCursorFresh
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourcePromiseCallerPhysical
 SourceSchedulerCursorRecordEntry SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace
 SourceParallelInstallBody SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeCursorBranch.
Module N:=SourceSchedulerNextReadyControl.
Section Result.
Context(T:Type).
Definition cursor s:=SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T s)).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Executed owner low high before after events choice:=
 if low<?high then exists ready,
 SourceParallelRuntimeCursorLocal.Executed T owner low high before after ready /\
 events=[N.SelectLocal;N.Decremented ready] /\
 choice=N.mkState(S low)high(if ready then N.Returned(Some low)else N.Stop)
 else SourceParallelRuntimeCursorFresh.Executed T ds owner low high before after events choice.
Theorem actual owner low high before after events choice:Executed owner low high before after events choice->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 unfold Executed;destruct(low<?high);intro Run.
 - destruct Run as[ready[Local Rest]];exact(SourceParallelRuntimeCursorLocal.actual T mode fuel pins ds hash parts base gate jobs owner low high before after ready Local).
 - exact(SourceParallelRuntimeCursorFresh.actual T mode fuel pins ds hash parts base gate jobs owner low high before after events choice Run).
Qed.
Theorem control stride programs prefix owner low high before after events choice:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after events choice->
 SourceSchedulerNextReadyTrace.Runs(length ds)(N.mkState low high N.Cursor)events choice.
Proof.
 intro Prefix;unfold Executed;destruct(low<?high);intro Run.
 - destruct Run as[ready[Local[Events Choice]]];subst events choice;
   exact(SourceParallelRuntimeCursorLocal.control T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before after ready Prefix Local).
 - exact(SourceParallelRuntimeCursorFresh.control T ds owner low high before after events choice Run).
Qed.
Theorem block stride programs prefix owner low high before after events choice:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Executed owner low high before after events choice->
 SourceSchedulerLocalCursor.blocks(cursor after)owner=(N.lo choice,N.hi choice).
Proof.
 intro Prefix;unfold Executed;destruct(low<?high);intro Run.
 - destruct Run as[ready[Local[Events Choice]]];subst choice;cbn[N.lo N.hi];
   exact(SourceParallelRuntimeCursorLocal.block T owner low high before after ready Local).
 - exact(SourceParallelRuntimeCursorFresh.block T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before after events choice Prefix Run).
Qed.
Theorem complete stride programs prefix owner low high before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceTypedRefGetCall.Available nat nat owner(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)))->
 SourceSchedulerLocalCursor.blocks(cursor before)owner=(low,high)->
 exists after events choice,Executed owner low high before after events choice.
Proof.
 intros Prefix Ready Available Block;destruct(low<?high)eqn:Test.
 - assert(Inside:low<high)by(apply Nat.ltb_lt;exact Test).
   destruct(SourceParallelRuntimeCursorLocal.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before Prefix Ready Block Inside)
    as[after[answer Local]].
   exists after,[N.SelectLocal;N.Decremented answer],(N.mkState(S low)high(if answer then N.Returned(Some low)else N.Stop)).
   unfold Executed;rewrite Test;exists answer;split;[exact Local|split;reflexivity].
 - assert(Empty:high<=low)by(apply Nat.ltb_ge;exact Test).
   destruct(SourceParallelRuntimeCursorFresh.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before Prefix Ready Available Block Empty)
    as[after[events[choice Fresh]]].
   exists after,events,choice;unfold Executed;rewrite Test;exact Fresh.
Qed.
End Program.
End Result.
End SourceParallelRuntimeCursorBranch.
Print Assumptions SourceParallelRuntimeCursorBranch.control.
Print Assumptions SourceParallelRuntimeCursorBranch.complete.
