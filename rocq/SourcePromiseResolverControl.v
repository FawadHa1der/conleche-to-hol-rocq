(** The source promise-resolution call retains each actual invocation,
    tick and return in the caller state. The worker's Resolve/Active
    phases select exactly those four cases of the existing primitive
    semantics, including the absent-promise branch. No generic caller
    trace or resolved-value certificate is an instruction premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFinePhase SourcePromiseClaimedPhase SourcePromiseClaimedScheduler SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseResolverControl.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner key:nat)(result:SourcePromiseFinePhase.Result).
Definition working s promises phase:=SourcePromiseCallerScheduler.state
 (SourcePromiseFineSchedulerExecution.working(SourcePromiseCallerScheduler.shared s)owner promises phase)
 (SourcePromiseCallerScheduler.pending s).
Definition At s:=
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner=SourcePromiseFinePhase.Resolve key result\/
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner=SourcePromiseFinePhase.Active key result.
Inductive Step:SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |advance:forall s promises phase,At s->
 SourcePromiseFinePhase.Step mode fuel pins ds hash parts owner
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))
 (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner)promises phase->
 Step s(working s promises phase).
Theorem record_frame before after:Step before after->
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before).
Proof. intro Run;destruct Run;reflexivity. Qed.
Theorem pending_frame before after:Step before after->
 SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before.
Proof. intro Run;destruct Run;reflexivity. Qed.
Theorem actual_one before after:Step before after->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key->
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intros Run Held;destruct Run as[s promises phase AtPhase Primitive].
 apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.worker;split|reflexivity].
 - exact Primitive.
 - unfold SourcePromiseClaimedPhase.Allowed;destruct AtPhase as[Resolve|Active];[rewrite Resolve|rewrite Active];exact Held.
Qed.
Inductive Runs:SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem actual before after:Runs before after->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro Held;[constructor|].
 eapply SourcePromiseCallerScheduler.more;[exact(actual_one s mid First Held)|].
 apply IH;rewrite(record_frame s mid First);exact Held.
Qed.
Theorem pending before after:Runs before after->SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;exact(pending_frame _ _ H)]. Qed.
Theorem records before after:Runs before after->
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;exact(record_frame _ _ H)]. Qed.
End Program.
End SourcePromiseResolverControl.
Print Assumptions SourcePromiseResolverControl.actual.
