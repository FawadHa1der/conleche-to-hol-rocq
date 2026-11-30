(** Completed actual deferred reads agree with the existing diagnostic
    worker's materialized final view. The trace therefore supplies exact
    lookup answers to that checker without identifying unresolved
    promises with returned empty slots. The complete checker evaluation
    must still be projected to its actual read trace. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredPromiseLookup SourceDeferredPromiseTrace
 SourceDeferredPromiseReadStable SourcePromiseArrayHistory SourceDiagnosticPromiseView
 SourceWorkerView SourceIndex SourceDeferredBase SourceDeferredView.
Unset Implicit Arguments.
Module SourceDiagnosticPromiseReadTrace.
Module L:=SourceDeferredPromiseLookup.
Module T:=SourceDeferredPromiseTrace.
Module A:=SourcePromiseArrayHistory.
Theorem snapshot states:T.snapshot states=SourceDiagnosticPromiseView.snapshot states.
Proof. reflexivity. Qed.
Definition Interpreted hash base states event:=match event with
 |T.Constant below name answer=>SourceIndex.find(SourceWorkerView.make hash base(SourceDiagnosticPromiseView.snapshot states)below)name=answer
 |T.Table below name answer=>SourceIndex.rawTable(SourceWorkerView.make hash base(SourceDiagnosticPromiseView.snapshot states)below)name=answer end.
Theorem complete hash base states events out:T.Trace hash base states events out->A.Good L.Slot states->
 Forall(Interpreted hash base out)events.
Proof.
 intros Run Good;pose proof(proj2(proj2(T.complete hash base states events out Run Good)))as All.
 eapply Forall_impl;[|exact All];intros event Read;destruct event;cbn[Interpreted T.Interpreted]in Read|-*.
 - rewrite SourceWorkerView.find,<-snapshot;exact Read.
 - rewrite SourceWorkerView.raw,<-snapshot;exact Read.
Qed.
Definition table hash base states below name:=match L.constant hash base states below name with
 |None=>None|Some None=>Some None|Some(Some _)=>L.table hash base states below name end.
Theorem table_sound hash base states out below name answer:A.Runs L.Slot states out->A.Good L.Slot states->
 table hash base states below name=Some answer->
 SourceIndex.findTable(SourceWorkerView.make hash base(SourceDiagnosticPromiseView.snapshot out)below)name=answer.
Proof.
 intros Run Good;unfold table;destruct(L.constant hash base states below name)as[[ci|]|]eqn:Read;[| |discriminate].
 - intro Raw;pose proof(SourceDeferredPromiseReadStable.constant hash base states out below name(Some ci)Run Good Read)as ConstOut.
   pose proof(SourceDeferredPromiseReadStable.table hash base states out below name answer Run Good Raw)as RawOut.
   rewrite SourceWorkerView.table;unfold SourceDeferredView.workerTable;rewrite<-snapshot.
   rewrite(L.constant_sound hash base out(T.snapshot out)below name(Some ci)(T.agrees out)ConstOut).
   eapply L.table_sound;[apply T.agrees|exact RawOut].
 - intro Equal;injection Equal as Answer;subst answer.
   pose proof(SourceDeferredPromiseReadStable.constant hash base states out below name None Run Good Read)as ConstOut.
   rewrite SourceWorkerView.table;unfold SourceDeferredView.workerTable;rewrite<-snapshot.
   rewrite(L.constant_sound hash base out(T.snapshot out)below name None(T.agrees out)ConstOut);reflexivity.
Qed.
End SourceDiagnosticPromiseReadTrace.
Print Assumptions SourceDiagnosticPromiseReadTrace.complete.
Print Assumptions SourceDiagnosticPromiseReadTrace.table_sound.
