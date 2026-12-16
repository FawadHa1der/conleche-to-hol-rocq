(** The selected mark-free install resumes after cleanup. Main's
    resolution won, so this worker observes Ignored on its very first
    resolver tick. The packet's goodB is then computed from the real
    cleanup value. The ordinary fresh-install theorem cannot be used
    here: it requires a previously unresolved promise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelSelectedClaim SourceParallelSelectedStopped
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopCleanup SourceParallelCallerMachine
 SourceParallelInstallBody SourceParallelPostCommitIO SourceParallelRuntimeCleanupTrace
 SourcePromiseCallerScheduler SourcePromiseFinePhase SourcePromiseFineSchedulerExecution
 SourcePromiseFineGlobalExecution SourcePromiseFineRecordAction SourcePromiseClaimedPhase
 SourcePromiseCheckingProgress SourcePromiseCallerChecking SourcePromiseGoodBProgress
 SourcePromiseCallerGoodB SourcePromiseGoodBInstruction SourcePromiseResolverControl
 SourcePromiseLookupAvailable SourcePromiseSlotProgram SourcePromiseClaimAcquired
 SourcePromiseProtocol SourcePromiseAtomic SourcePromiseSlots SourcePromiseForeignScheduler
 SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket SourceDeferredPromiseLookup
 SourceInstallPublicationControl SourceInstallPublicationPreservation SourceInstallRecordState
 SourceTypedRefProtocol SourcePromiseSignalInstruction ExportRoundsSet.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedResolve.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Module Claim:=SourceParallelSelectedClaim.
Module Race:=SourceParallelSelectedStopped.
Module Pub:=SourceInstallPublicationControl.
Module Step:=SourcePromiseFinePhase.
Module Act:=SourcePromiseFineRecordAction.
Module Check:=SourcePromiseCallerChecking.
Module Resolve:=SourcePromiseResolverControl.
Module Slot:=SourcePromiseSlotProgram.
Module Good:=SourcePromiseCallerGoodB.
Module GI:=SourcePromiseGoodBInstruction.
Module Packet:=SourceDiagnosticInstallPacket.
Module Result:=SourceDiagnosticWorkerResult.

Definition array s := Body.promises (Fine.body (PS.shared s)).
Definition phase s := Fine.workers (PS.shared s) 1.
Definition records s := Fine.records (PS.shared s).
Local Notation wait := SourcePromiseSignalInstruction.wait.
Definition mainCell :=
 let initial:=Q.initial D.Slot in
 let invoked:=Q.update D.Slot initial 0 (Q.Fast D.Slot (Some D.empty)) in
 let waiting:=Q.update D.Slot invoked 0 (Q.Waiting D.Slot (Some D.empty)) in
 let checking:=Q.change D.Slot waiting 0 (Q.Checking D.Slot (Some D.empty)) None (Some 0) in
 let publishing:=Q.update D.Slot checking 0 (Q.Publishing D.Slot (Some D.empty)) in
 let unlocking:=Q.change D.Slot publishing 0 (Q.Unlocking D.Slot) (Some (Some D.empty)) (Some 0) in
 Q.change D.Slot unlocking 0 (Q.Done D.Slot) (Some (Some D.empty)) None.
Definition offered result := Some (Result.slotOfRes result).
Definition pending result :=
 Q.update D.Slot mainCell 1 (Q.Fast D.Slot (offered result)).
Definition ignored result := Q.update D.Slot (pending result) 1 (Q.Done D.Slot).

Lemma winner runtime : Serial 1 runtime -> slots runtime=[mainCell].
Proof.
 intros (cell & Run & Stored & Done & Array).
 change (Some mainCell=Some cell) in Run. injection Run as Same.
 subst cell. exact Array.
Qed.

Lemma lost result :
 Q.invoke D.Slot 1 (offered result) mainCell=Some (pending result) /\
 Q.tick D.Slot 1 (pending result)=Some (ignored result,Q.Ignored D.Slot (offered result)) /\
 Q.stored D.Slot (ignored result)=Some (Some D.empty) /\
 Q.threads D.Slot (ignored result) 1=Q.Done D.Slot /\
 Q.threads D.Slot (ignored result) 0=Q.Done D.Slot /\
 Q.mutex D.Slot (ignored result)=None.
Proof. repeat split;reflexivity. Qed.

Lemma readable result i : D.slot [ignored result] i=Some (nth_error [D.empty] i).
Proof. destruct i as [|[|i]];reflexivity. Qed.

Lemma valid_ticket : Pub.Valid Body.Packet Claim.held.
Proof.
 assert (Invoked:Pub.Valid Body.Packet Claim.waiting).
 { eapply SourceInstallPublicationPreservation.step;[apply Pub.initialized|].
   eapply Pub.claim with (owner:=1). reflexivity. }
 assert (Held:Pub.Valid Body.Packet Claim.acquired).
 { eapply SourceInstallPublicationPreservation.step;[exact Invoked|].
   eapply Pub.tick with (owner:=1) (event:=P.Silent). reflexivity. }
 eapply SourceInstallPublicationPreservation.step;[exact Held|].
 eapply Pub.tick with (owner:=1) (event:=P.Modify 1 (SourceInstallRecordState.Free Body.Packet)
   true (SourceInstallRecordState.Taken Body.Packet)). reflexivity.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate:nat).
Local Notation ds := (d::[]).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate 2).
Local Notation checking := (Check.Runs mode fuel pins ds hash parts base gate 2 1 0).
Local Notation resolution := (Resolve.Runs mode fuel pins ds hash parts 1 0).
Local Notation reads := (Good.Runs mode fuel pins ds hash parts base gate 2 1 0).
Local Notation program := (Step.goodB ds hash parts 0).
Local Notation make := (Packet.make 0).

Lemma resolve computed result :
 phase computed=Step.Resolve 0 result -> array computed=[mainCell] ->
 exists resolved,
 resolution result computed resolved /\
 phase resolved=Step.GoodB 0 result (program result) /\
 array resolved=[ignored result] /\
 Body.scheduler (Fine.body (PS.shared resolved))=Body.scheduler (Fine.body (PS.shared computed)) /\
 PS.pending resolved=PS.pending computed /\ wait resolved=wait computed.
Proof.
 intros Phase Cells.
 set (started:=Resolve.working 1 computed [pending result] (Step.Active 0 result)).
 set (done:=Resolve.working 1 started [ignored result] (Step.Active 0 result)).
 set (ready:=Resolve.working 1 done [ignored result] (Step.GoodB 0 result (program result))).
 destruct (lost result) as (Invoke & Tick & Stored & Ended & Other).
 exists ready. split;[|repeat split;reflexivity].
 unfold array in Cells. unfold phase in Phase.
 eapply Resolve.more with (mid:=started).
 - unfold started. apply Resolve.advance.
   + left. exact Phase.
   + rewrite Phase,Cells.
     change (Step.Step mode fuel pins ds hash parts 1 [mainCell] (Step.Resolve 0 result)
       (ExportRoundsSet.set (Q.State D.Slot) [mainCell] 0 (pending result))
       (Step.Active 0 result)).
     eapply Step.invoke;[reflexivity|exact Invoke].
 - eapply Resolve.more with (mid:=done).
   + unfold done. apply Resolve.advance.
     * right. reflexivity.
     * change (Step.Step mode fuel pins ds hash parts 1 [pending result] (Step.Active 0 result)
         (ExportRoundsSet.set (Q.State D.Slot) [pending result] 0 (ignored result))
         (Step.Active 0 result)).
       eapply Step.tick;[reflexivity|exact Tick].
   + eapply Resolve.more with (mid:=ready).
     * unfold ready. apply Resolve.advance.
       -- right. reflexivity.
       -- change (Step.Step mode fuel pins ds hash parts 1 [ignored result] (Step.Active 0 result)
            [ignored result] (Step.GoodB 0 result (program result))).
          eapply Step.resolved;[reflexivity|exact Ended].
     * constructor.
Qed.

(** Every read is callable after cleanup, including out-of-range indices.
    This computes the actual boolean consumed by the packet constructor. *)
Lemma read_all result (code:Slot.Program bool) :
 forall before,phase before=Step.GoodB 0 result code -> array before=[ignored result] ->
 exists after, reads result before after /\
 phase after=Step.Ready 0 (make result (Slot.interpret bool code [D.empty])) /\
 Fine.body (PS.shared after)=Fine.body (PS.shared before) /\
 PS.pending after=PS.pending before.
Proof.
 induction code as [value|index next IH];intros before At Cells;unfold phase in At.
 - exists (Good.local before 1 (Step.Ready 0 (make result value))). split.
   + eapply Good.query;[rewrite At;apply GI.packet|constructor].
   + split;[apply SourcePromiseGoodBProgress.selected|].
     split;[apply SourcePromiseGoodBProgress.body|reflexivity].
 - set (answer:=nth_error [D.empty] index).
   set (mid:=Good.local before 1 (Step.GoodB 0 result (next answer))).
   destruct (IH answer mid (SourcePromiseGoodBProgress.selected before 1 _) Cells)
     as (after & Rest & Ready & Frame & Pending).
   exists after. split.
   + eapply Good.query with (phase:=Step.GoodB 0 result (next answer)).
     * rewrite At. apply GI.read. change (D.slot (array before) index=Some answer).
       rewrite Cells. apply readable.
     * exact Rest.
   + exact (conj Ready (conj (eq_trans Frame (SourcePromiseGoodBProgress.body before 1 (Step.GoodB 0 result (next answer)))) Pending)).
Qed.

Definition packet result := make result (Slot.interpret bool (program result) [D.empty]).

Definition AfterStop before result after :=
 exists computed resolved,
 checking before computed /\
 phase computed=Step.Resolve 0 result /\
 resolution result computed resolved /\
 phase resolved=Step.GoodB 0 result (program result) /\
 reads result resolved after /\
 history before after /\
 phase after=Step.Ready 0 (packet result) /\
 array after=[ignored result] /\
 records after=[Claim.held] /\ PS.pending after 1=None /\ Claim.Unused after /\
 Body.scheduler (Fine.body (PS.shared after))=Body.scheduler (Fine.body (PS.shared before)).

Theorem resume before :
 0<parts -> Claim.live_record before -> array before=[mainCell] ->
 exists result after,AfterStop before result after.
Proof.
 intros Positive Ticket Initial.
 pose proof (Claim.owns _ Ticket) as Owned.
 destruct Ticket as (Records & Idle & Free & Wait & Empty).
 assert (Valid:SourcePromiseForeignScheduler.Valid (PS.shared before)).
 { unfold SourcePromiseForeignScheduler.Valid. rewrite Records.
   constructor;[exact valid_ticket|constructor]. }
 destruct (SourcePromiseCheckingProgress.complete mode fuel pins ds hash parts base gate
   2 1 0 before d Positive eq_refl Idle ltac:(intros i Impossible;lia))
   as (computed & result & Run & Phase & BodyFrame & Pending).
 assert (Cells:array computed=[mainCell]).
 { unfold array. rewrite BodyFrame. exact Initial. }
 destruct (resolve computed result Phase Cells)
   as (resolved & ResolveRun & Done & Filled & Same & Stable & Keep).
 destruct (read_all result (program result) resolved Done Filled)
   as (after & Reads & Ready & Complete & Finish).
 assert (Path:history before after).
 { eapply SourcePromiseClaimAcquired.append.
   - exact (proj1 (Check.projected mode fuel pins ds hash parts base gate 2 1 0
       _ _ Run Valid Owned)).
   - eapply SourcePromiseClaimAcquired.append.
     + eapply Resolve.actual;[exact ResolveRun|].
       unfold Fine.records. rewrite BodyFrame. exact Owned.
     + exact (Good.actual mode fuel pins ds hash parts base gate 2 1 0 result _ _ Reads). }
 assert (Scheduler:Body.scheduler (Fine.body (PS.shared after))=
     Body.scheduler (Fine.body (PS.shared before))).
 { rewrite Complete,Same,BodyFrame. reflexivity. }
 exists result,after,computed,resolved.
 split;[exact Run|split;[exact Phase|split;[exact ResolveRun|split;[exact Done|]]]].
 split;[exact Reads|split;[exact Path|split;[exact Ready|split]]].
 - unfold array. rewrite Complete. exact Filled.
 - split.
   + unfold records,Fine.records. rewrite Scheduler. exact Records.
   + split;[rewrite Finish,Stable,Pending;exact Free|split;[|exact Scheduler]].
     split;[|rewrite Scheduler;exact Empty].
     unfold SourcePromiseSignalInstruction.wait in *. rewrite Complete,Keep,BodyFrame. exact Wait.
Qed.

Theorem resumed_fault sharedId tStart k total times ms ns flush error :
 0<parts -> exists stopped result after,
 Race.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 CT.stopped W.Value stopped /\
 AfterStop (C.caller W.Value stopped) result after /\
 Q.tick D.Slot 1 (pending result)=Some (ignored result,Q.Ignored D.Slot (offered result)) /\
 Q.stored D.Slot (ignored result)=Some (Some D.empty).
Proof.
 intro Positive.
 destruct (Race.interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error) as (stopped & RaceRun & Held & SerialNow & Stopped).
 destruct (resume _ Positive Held (winner _ SerialNow)) as (result & after & Done).
 destruct (lost result) as (_ & Tick & Stored & _).
 exists stopped,result,after.
 exact (conj RaceRun (conj Stopped (conj Done (conj Tick Stored)))).
Qed.
End Program.
End SourceParallelSelectedResolve.
Print Assumptions SourceParallelSelectedResolve.resumed_fault.
