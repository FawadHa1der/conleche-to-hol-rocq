(** Composition state for literal source queue calls. Each pending
    primitive retains its checked continuation; ready states expose the
    next instruction of the same source program. *)
From ConLeche Require Import SourceDeferredCallerProgram SourceSchedulerRawDeferredState
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller.
Unset Implicit Arguments.
Module SourceSchedulerDeferredCallerState.
Section Payload.
Context(V:Type).
Inductive State:=Ready(shared:SourceSchedulerRawDeferredState.State V)(program:SourceDeferredCallerProgram.Program)|Reading(state:SourceSchedulerCountReadCaller.State V)|Tree(state:SourceSchedulerTreeModifyCaller.State V)|Counting(state:SourceSchedulerCountModifyCaller.State V)|Locking(state:SourceSchedulerDeferredLockCaller.State V).
Definition shared s:=match s with Ready shared _=>shared|Reading state=>SourceSchedulerCountReadCaller.shared V state|Tree state=>SourceSchedulerTreeModifyCaller.shared V state|Counting state=>SourceSchedulerCountModifyCaller.shared V state|Locking state=>SourceSchedulerDeferredLockCaller.shared V state end.
Definition view s:=match s with Ready _ program=>program|Reading state=>SourceSchedulerCountReadCaller.view V state|Tree state=>SourceSchedulerTreeModifyCaller.view V state|Counting state=>SourceSchedulerCountModifyCaller.view V state|Locking state=>SourceSchedulerDeferredLockCaller.view V state end.
Definition Valid who hash base gate ds jobs s:=match s with
 |Ready shared _=>SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs shared
 |Reading state=>SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs state
 |Tree state=>SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs state
 |Counting state=>SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs state
 |Locking state=>SourceSchedulerDeferredLockCaller.Valid V who hash base gate ds jobs state end.
Theorem initialized who hash base gate ds jobs program:Valid who hash base gate ds jobs(Ready(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)program).
Proof. apply SourceSchedulerRawDeferredState.initialized. Qed.
End Payload.
End SourceSchedulerDeferredCallerState.
Print Assumptions SourceSchedulerDeferredCallerState.initialized.
