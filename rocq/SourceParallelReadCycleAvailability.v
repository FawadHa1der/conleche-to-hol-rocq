(** Availability is preserved by every represented nextReady iteration,
    including its literal idle path. It is a derived invariant of the
    concrete calls, not an extra condition on their result states. *)
From ConLeche Require Import Syntax SourceParallelReadCursorAvailability SourceParallelReadIdleGlobalFrame
 SourceParallelReadNextReadyCycle SourceParallelRuntimeNextReadyCursor SourceParallelRuntimeNextReadyPrelude
 SourceParallelRuntimeReadMachine SourceParallelReadCalls.
Unset Implicit Arguments.
Module SourceParallelReadCycleAvailability.
Module A:=SourceParallelReadCursorAvailability.
Module F:=SourceParallelReadIdleGlobalFrame.
Module R:=SourceParallelRuntimeReadMachine.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem selected owner low high before after events next:
 R.Valid T ds hash base gate jobs before->
 SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before after events next->
 A.Ready T owner before->A.Ready T owner after.
Proof.
 intros Valid Run Available;destruct Run as[after events answer Prelude|middle after first last choice Prelude Cursor].
 - eapply F.ready;[eapply F.prelude;exact Prelude|exact Available].
 - pose proof(F.ready T owner before middle(F.prelude T ds hash base gate jobs owner low high before middle first _ Prelude)Available)as MiddleReady.
   destruct(SourceParallelRuntimeNextReadyPrelude.actual T mode fuel pins ds hash parts base gate jobs owner low high before middle first _ Prelude)as[visits Actual].
   assert(MiddleValid:R.Valid T ds hash base gate jobs middle).
   { eapply(R.history T mode fuel pins ds hash parts base gate jobs before visits middle);[apply R.included;exact Actual|exact Valid]. }
   exact(A.branch T mode fuel pins ds hash parts base gate jobs owner low high middle after last choice MiddleValid Cursor MiddleReady).
Qed.
Theorem cycle owner low high before after events next:
 R.Valid T ds hash base gate jobs before->
 SourceParallelReadNextReadyCycle.Executed T ds hash base gate jobs owner low high before after events next->
 A.Ready T owner before->A.Ready T owner after.
Proof.
 intros Valid Run Available;destruct Run.
 - eapply selected;[exact Valid|exact H|exact Available].
 - eapply selected;[exact Valid|exact H|exact Available].
 - eapply(F.idle_ready T ds hash base gate jobs owner owner _ _ _ _ _);[exact H0|].
   eapply selected;[exact Valid|exact H|exact Available].
Qed.
End Program.
End SourceParallelReadCycleAvailability.
Print Assumptions SourceParallelReadCycleAvailability.selected.
Print Assumptions SourceParallelReadCycleAvailability.cycle.
