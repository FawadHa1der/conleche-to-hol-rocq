(** The actual idle path, including locked reads and real notifications,
    preserves dependency counters and cursor blocks. Caller availability
    therefore survives sleeping and resumption without an endpoint oracle. *)
From ConLeche Require Import Syntax SourceSchedulerQueueGlobalFrame SourceParallelRuntimeSchedulerFrame
 SourceParallelRuntimeReadMachine SourcePromiseCallerLockedRead SourceParallelRuntimeControlledPop
 SourceParallelRuntimeNextReadyPrelude SourceParallelRuntimeControlledStopRead
 SourceParallelRuntimeIdleMutex SourceParallelReadIdleControl SourceParallelReadCursorAvailability
 SourceParallelReadCalls SourceSchedulerLocalCursor SourceParallelRuntimeCursorBranch SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadIdleGlobalFrame.
Module F:=SourceParallelRuntimeSchedulerFrame.
Module R:=SourceParallelRuntimeReadMachine.
Module I:=SourceParallelReadIdleControl.
Module A:=SourceParallelReadCursorAvailability.
Section Program.
Context(T:Type).
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem read owner before after value:R.Read T ds hash base gate jobs owner before after value->F.Frame T before after.
Proof.
 intros[caller[[physical[Read Caller]]After]];subst after caller.
 exact(SourceSchedulerQueueGlobalFrame.read SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ _ Read).
Qed.
Theorem pop owner before after value:
 SourceParallelRuntimeControlledPop.Call T ds hash base gate jobs owner before after value->F.Frame T before after.
Proof.
 intros[physical[Pop After]];subst after.
 exact(SourceSchedulerQueueGlobalFrame.pop SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ _ Pop).
Qed.
Theorem prelude owner low high before after events next:
 SourceParallelRuntimeNextReadyPrelude.Executed T ds hash base gate jobs owner low high before after events next->
 F.Frame T before after.
Proof.
 intros[middle[stopped[Read Rest]]];destruct stopped.
 - destruct Rest as[After Rest];subst after;eapply F.stop;exact Read.
 - destruct Rest as[value[Pop Rest]];eapply F.trans;[eapply F.stop;exact Read|eapply pop;exact Pop].
Qed.
Theorem idle_step owner control before event next after:
 I.Step T ds hash base gate jobs owner control before event next after->F.Frame T before after.
Proof.
 intro Run;destruct Run.
 all:try solve[eapply SourceParallelRuntimeIdleMutex.frame;exact H].
 - eapply F.stop;exact H.
 - eapply read;exact H0.
 - eapply SourceParallelRuntimeIdleMutex.frame;exact H0.
Qed.
Theorem idle owner control before events next after:
 I.Runs T ds hash base gate jobs owner control before events next after->F.Frame T before after.
Proof.
 intro Run;induction Run;[reflexivity|eapply F.trans;[eapply idle_step;exact H|exact IHRun]].
Qed.
Theorem ready owner before after:F.Frame T before after->A.Ready T owner before->A.Ready T owner after.
Proof.
 intros Frame[Counts Cursor];split.
 - eapply F.ready;[exact Frame|exact Counts].
 - unfold SourceParallelReadCalls.scheduler;rewrite(F.reference T before after Frame);exact Cursor.
Qed.
Theorem idle_ready caller owner control before events next after:
 I.Runs T ds hash base gate jobs owner control before events next after->
 A.Ready T caller before->A.Ready T caller after.
Proof. intros Run Available;apply ready with(before:=before);[eapply idle;exact Run|exact Available]. Qed.
Theorem idle_block owner control before events next after:
 I.Runs T ds hash base gate jobs owner control before events next after->forall caller,
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T after)caller=
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T before)caller.
Proof.
 intros Run caller;unfold SourceParallelRuntimeCursorBranch.cursor;rewrite(F.cursor T before after(idle _ _ _ _ _ _ Run));reflexivity.
Qed.
End Program.
End SourceParallelReadIdleGlobalFrame.
Print Assumptions SourceParallelReadIdleGlobalFrame.idle.
Print Assumptions SourceParallelReadIdleGlobalFrame.idle_ready.
