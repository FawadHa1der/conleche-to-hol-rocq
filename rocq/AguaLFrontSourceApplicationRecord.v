(** A successful application record with non-sentinel fn/arg payloads
    produces the exact source ERApp, with the same encoded endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas
 AguaLFrontSourceApplicationPayload AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorAppExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose
 AguaLFrontSourceRecord AguaLFrontSourceRecordEntryPayload AguaLFrontSourceRecordPayloadRelation
 AguaLFrontSourceObjectPrefix AguaLFrontSourceApplicationPayload AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceApplicationRecord.
Theorem application_record m i endpoint fn arg spare0 spare1:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kApp 3 i=[endpoint;fn;arg;spare0;spare1] ->
 endpoint<>W 0 ->fn<>W 18446744073709551615 ->arg<>W 18446744073709551615 ->
 exists ending,ScanCursorAppExpr.scanAppExpr(frontInput m)i=
  Success(ERApp(Z.to_nat(U fn))(Z.to_nat(U arg)))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Size Record Nonzero Fn Arg.
 pose proof(source_record_entry_payload ScanCursorAppExpr.fields m kApp 3 AppPayload i(0%nat,0%nat)
  (AguaLFrontSourceRecordSchemas.application m)(application_payloads m Size)initial)as Related.
 rewrite Record in Related;rewrite ScanCursorAppExpr.generic.
 destruct(scanObject ScanCursorAppExpr.fields 3(0%nat,0%nat)(frontInput m)i)as[[an fnn]ending|tag errorPosition]eqn:Read.
 - cbn[successOnly PayloadResult]in Related;destruct Related as[o[Values Related]].
   unfold payloadWords in Values;injection Values as Endpoint FnWord ArgWord Spare0 Spare1.
   exists ending;split;[|exact Endpoint].
   cbn[mapResult ScanCursorAppExpr.finish fst snd];unfold AppPayload in Related;cbn[fst snd]in Related.
   destruct Related as[FnValue ArgValue];rewrite FnWord in Fn|-*;rewrite ArgWord in Arg|-*.
   rewrite(FnValue Fn),(ArgValue Arg);reflexivity.
 - cbn[successOnly PayloadResult]in Related;unfold subRecordError in Related.
   injection Related as Endpoint FnWord ArgWord Spare0 Spare1;contradiction.
Qed.
End AguaLFrontSourceApplicationRecord.
Print Assumptions AguaLFrontSourceApplicationRecord.application_record.
