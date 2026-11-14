(** Extract two accepted numeric payloads from the generic source slot loop.
    Concrete binder/name wrappers discharge both local slot contracts. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload AguaLFrontSourceRecordEndpoint
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas
 AguaLFrontSourceApplicationPayload AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorAppExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose
 AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload AguaLFrontSourceRecordEndpoint AguaLFrontSourceRecordPayloadRelation
 AguaLFrontSourceObjectPrefix AguaLFrontSourceApplicationPayload AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePairRecord.
Theorem pair_record fields m kind required i endpoint first second spare0 spare1:
 SlotEndpoints fields m kind ->SlotPayloads fields m AppPayload ->
 sourceRecord m kind required i=[endpoint;first;second;spare0;spare1] ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,scanObject fields required(0%nat,0%nat)(frontInput m)i=
  Success(Z.to_nat(U second),Z.to_nat(U first))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Slots Payloads Record Nonzero Fn Arg.
 pose proof(source_record_entry_payload fields m kind required AppPayload i(0%nat,0%nat) Slots Payloads initial)as Related.
 rewrite Record in Related.
 destruct(scanObject fields required(0%nat,0%nat)(frontInput m)i)as[[an fnn]ending|tag errorPosition]eqn:Read.
 - cbn[successOnly PayloadResult]in Related;destruct Related as[o[Values Related]].
   unfold payloadWords in Values;injection Values as Endpoint FnWord ArgWord Spare0 Spare1.
   exists ending;split;[|exact Endpoint].
   unfold AppPayload in Related;cbn[fst snd]in Related.
   destruct Related as[FnValue ArgValue];rewrite FnWord in Fn|-*;rewrite ArgWord in Arg|-*.
   rewrite(FnValue Fn),(ArgValue Arg);reflexivity.
 - cbn[successOnly PayloadResult]in Related;unfold subRecordError in Related.
   injection Related as Endpoint FnWord ArgWord Spare0 Spare1;contradiction.
Qed.
End AguaLFrontSourcePairRecord.
Print Assumptions AguaLFrontSourcePairRecord.pair_record.
