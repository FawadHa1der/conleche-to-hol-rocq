(** Connect resolved slot promises to the actual rich install worker.
    A logical snapshot fills unresolved entries with empty slots; the
    worker-prefix theorem proves those future entries cannot affect this
    record's result. Publication itself executes the promise protocol. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseProtocol SourcePromiseSlots SourceDeferredBase
 SourcePredictionLookup SourcePublishedCommit SourceDiagnosticWorkerResult SourceDiagnosticWorkerPrefix
 SourceWorkerSlotPrefix SourceDiagnosticConstructedInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPromiseView.
Module P:=SourcePromiseProtocol.
Module S:=SourcePromiseSlots.
Module W:=SourceDiagnosticWorkerResult.
Module C:=SourceDiagnosticConstructedInstall.
Definition Slot:=(list ConstantInfo*list ProjTable)%type.
Definition empty:Slot:=([],[]).
Definition read:=S.read Slot empty.
Definition value state:=match read state with Some out=>out|None=>empty end.
Definition snapshot(states:list(P.State Slot)):SourceDeferredBase.Slots:=map value states.
Definition worker mode fuel pins ds hash parts states k:=W.workerRes mode fuel pins ds hash
 (SourcePredictionLookup.actual ds hash parts)(snapshot states)(SourcePublishedCommit.counters ds hash parts)k.
Definition publish mode fuel pins ds hash parts states w k:=
 S.publish Slot w k(W.slotOfRes(worker mode fuel pins ds hash parts states k))states.
Theorem observed states k state slot:nth_error states k=Some state->read state=Some slot->
 nth_error(snapshot states)k=Some slot.
Proof. intros At Read;unfold snapshot;rewrite nth_error_map,At;cbn[option_map];unfold value;rewrite Read;reflexivity. Qed.
Theorem prefix before states slots:
 (forall k,k<before->exists state slot,nth_error states k=Some state /\ read state=Some slot /\ nth_error slots k=Some slot)->
 SourceWorkerSlotPrefix.EqualBefore before(snapshot states)slots.
Proof.
 intros Ready k Inside;destruct(Ready k Inside)as[state[slot[At[Read Target]]]].
 transitivity(Some slot);[exact(observed states k state slot At Read)|symmetry;exact Target].
Qed.
Theorem computed_publication mode fuel pins ds hash parts states w k:
 0<parts->k<length ds->nth_error states k=Some(P.initial Slot)->
 SourceWorkerSlotPrefix.EqualBefore k(snapshot states)(C.slots mode fuel pins ds hash parts)->
 exists next out,publish mode fuel pins ds hash parts states w k=Some next /\
 nth_error next k=Some out /\ read out=Some(W.slotOfRes(W.workerRes mode fuel pins ds hash
  (SourcePredictionLookup.actual ds hash parts)(C.slots mode fuel pins ds hash parts)
  (SourcePublishedCommit.counters ds hash parts)k)) /\
 (forall j,j<>k->nth_error next j=nth_error states j).
Proof.
 intros Parts Inside Initial Prefix.
 pose proof(SourceDiagnosticWorkerPrefix.worker mode fuel pins ds hash parts k(snapshot states)
  (C.slots mode fuel pins ds hash parts)Parts Inside Prefix)as Worker.
 destruct(S.unresolved_publication Slot empty w k(W.slotOfRes(worker mode fuel pins ds hash parts states k))
   states(P.initial Slot)Initial(P.initial_good Slot)eq_refl eq_refl(or_introl eq_refl))
 as[next[out[Published[At[Read Others]]]]].
 exists next,out;split;[exact Published|split;[exact At|split;[|exact Others]]].
 unfold worker in Read;rewrite Worker in Read;exact Read.
Qed.
End SourceDiagnosticPromiseView.
Print Assumptions SourceDiagnosticPromiseView.computed_publication.
