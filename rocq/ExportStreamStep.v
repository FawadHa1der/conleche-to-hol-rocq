(** The source pre-scanned chunk step, including its carried-tail fallback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Frontend ScanTypes ExportLocated ExportFastDriver ExportFailureObservation ExportStreamScan ExportStreamFusion.
Import ListNotations.
Unset Implicit Arguments.
Module ExportStreamStep.
Definition pack(buffer:list nat)total(result:ExportLocated.Result(StateD*nat*nat)):
 ExportLocated.Result(StateD*list nat*nat*nat):=match result with
 |inl reason=>inl reason|inr(next,number,tail)=>inr(next,skipn tail buffer,number,total+length buffer)end.
Definition chunkStepS width st carry number total buffer scanned:=match carry with
 |[]=>if width<=?total+length buffer then inl ExportLocated.SizeFailure else
    pack buffer total(ExportStreamScan.applyScanned st scanned number)
 |_=>ExportFastDriver.chunkStep width st carry number total buffer end.
Lemma pack_observation buffer total lhs rhs:
 ExportFailureObservation.result lhs=ExportFailureObservation.result rhs->
 ExportFailureObservation.result(pack buffer total lhs)=ExportFailureObservation.result(pack buffer total rhs).
Proof.
 destruct lhs as[e|[[st n]tail]],rhs as[e'|[[st' n']tail']];cbn[ExportFailureObservation.result pack];intro Equal;
 try discriminate;inversion Equal;reflexivity.
Qed.
Theorem chunk_step width st carry number total buffer:
 ExportFailureObservation.result(chunkStepS width st carry number total buffer(ExportStreamScan.scanChunk width buffer))=
 ExportFailureObservation.result(ExportFastDriver.chunkStep width st carry number total buffer).
Proof.
 destruct carry as[|c carry];[|reflexivity];unfold chunkStepS,ExportFastDriver.chunkStep.
 destruct(width<=?total+length buffer);[reflexivity|].
 change(ExportFailureObservation.result(pack buffer total(ExportStreamScan.applyScanned st(ExportStreamScan.scanChunk width buffer)number))=
   ExportFailureObservation.result(pack buffer total(ExportFastDriver.feedChunk width st buffer 0 number))).
 apply pack_observation;apply ExportStreamFusion.scan_chunk.
Qed.
End ExportStreamStep.
Print Assumptions ExportStreamStep.chunk_step.
