(** Construct the literal workerRes query path from actual earlier-slot
    availability. Each lookup consumes its real answer; the caller's body and
    pending record operation remain unchanged. No checker result is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerChecking SourcePromiseCheckingInstruction SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourcePromiseQueryProgram
 SourcePromiseWorkerProgram SourcePromiseLookupAvailable SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseCheckingProgress.
Lemma selected before owner phase:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseCallerChecking.local before owner phase))owner=phase.
Proof. unfold SourcePromiseCallerChecking.local,SourcePromiseFineSchedulerExecution.working;cbn[SourcePromiseCallerScheduler.shared SourcePromiseFineSchedulerExecution.workers];unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma body before owner phase:SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseCallerChecking.local before owner phase))=SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before).
Proof. destruct before as[[body workers]pending];destruct body;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem queries program:0<parts->forall before,
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Checking key program->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->
 exists after result,SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key before after /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Resolve key result /\ SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before) /\ SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before.
Proof.
 intro Parts;induction program as[value|name continuation IH|name continuation IH];intros before Phase Available.
 - exists(SourcePromiseCallerChecking.local before owner(SourcePromiseFinePhase.Resolve key value)),value;split.
   + eapply SourcePromiseCallerChecking.query;[rewrite Phase;apply SourcePromiseCheckingInstruction.checked|constructor].
   + split;[apply selected|split;[apply body|reflexivity]].
 - destruct(SourcePromiseLookupAvailable.constant ds hash parts key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))Parts Available name)as[answer Read].
   destruct(IH answer(SourcePromiseCallerChecking.local before owner(SourcePromiseFinePhase.Checking key(continuation answer)))(selected before owner _ )Available)
   as(after & result & Run & Final & Body & Pending).
   exists after,result;split.
   + eapply SourcePromiseCallerChecking.query;[rewrite Phase;eapply SourcePromiseCheckingInstruction.constant;exact Read|exact Run].
   + split;[exact Final|split;[rewrite body in Body;exact Body|exact Pending]].
 - destruct(SourcePromiseLookupAvailable.table ds hash parts key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))Parts Available name)as[answer Read].
   destruct(IH answer(SourcePromiseCallerChecking.local before owner(SourcePromiseFinePhase.Checking key(continuation answer)))(selected before owner _ )Available)
   as(after & result & Run & Final & Body & Pending).
   exists after,result;split.
   + eapply SourcePromiseCallerChecking.query;[rewrite Phase;eapply SourcePromiseCheckingInstruction.table;exact Read|exact Run].
   + split;[exact Final|split;[rewrite body in Body;exact Body|exact Pending]].
Qed.
Theorem complete before d:0<parts->nth_error ds key=Some d->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Idle->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->
 exists after result,SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key before after /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Resolve key result /\ SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before) /\ SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before.
Proof.
 intros Parts At Idle Available.
 destruct(queries(SourcePromiseWorkerProgram.program mode fuel pins d)Parts(SourcePromiseCallerChecking.local before owner(SourcePromiseFinePhase.Checking key(SourcePromiseWorkerProgram.program mode fuel pins d)))(selected before owner _)Available)
 as(after & result & Run & Final & Body & Pending).
 exists after,result;split.
 - eapply SourcePromiseCallerChecking.query;[rewrite Idle;eapply SourcePromiseCheckingInstruction.start;exact At|exact Run].
 - split;[exact Final|split;[rewrite body in Body;exact Body|exact Pending]].
Qed.
End Program.
End SourcePromiseCheckingProgress.
