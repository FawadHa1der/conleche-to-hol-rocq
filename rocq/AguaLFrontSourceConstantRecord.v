(** Complete constant record denotation and the exact source natural-list
    observation at its stored pointer. Required-key checking supplies presence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntrySeenPayload
 AguaLFrontSourceRecordSeenPayload AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas
 AguaLFrontSourceConstantPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorConstExpr.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose
 AguaLFrontSourceRecord AguaLFrontSourceRecordEntrySeenPayload AguaLFrontSourceRecordSeenPayload
 AguaLFrontSourceObjectPrefix AguaLFrontSourceConstantPayload AguaLFrontSourceRecordPresence
 AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceConstantRecord.
Theorem constant_record m i endpoint spare0 pointer spare2 name:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kConst 3 i=[endpoint;spare0;pointer;spare2;name] ->
 endpoint<>W 0 ->name<>W 18446744073709551615 ->
 exists levels ending,ScanCursorConstExpr.scanConstExpr(frontInput m)i=
  Success(ERConst(Z.to_nat(U name))levels)ending /\ endpoint=W(Z.of_nat ending)/\ListPointer m pointer levels.
Proof.
 intros Size Record Nonzero Name.
 pose proof(source_record_entry_seen_payload ScanCursorConstExpr.fields m kConst 3(ConstPayload m)i(0%nat,[])
  (AguaLFrontSourceRecordSchemas.constant m)(constant_payloads m Size)(initial m))as Related.
 rewrite Record in Related;rewrite ScanCursorConstExpr.generic.
 destruct(scanObject ScanCursorConstExpr.fields 3(0%nat,[])(frontInput m)i)as[[nm us]ending|tag errorPosition]eqn:Read.
 - cbn[successOnly SeenPayloadResult]in Related;destruct Related as[seen[o[Required[Values Related]]]].
   unfold payloadWords in Values;injection Values as Endpoint Spare0 Pointer Spare2 NameWord.
   destruct Related as[NameValue ListValue];cbn[fst snd]in NameValue,ListValue.
   specialize(ListValue(required_three seen Required));rewrite NameWord in Name|-*;rewrite Pointer.
   exists us,ending;repeat split;try assumption.
   cbn[mapResult ScanCursorConstExpr.finish fst snd];rewrite(NameValue Name);reflexivity.
 - cbn[successOnly SeenPayloadResult]in Related;unfold subRecordError in Related.
   injection Related as Endpoint Spare0 Pointer Spare2 NameWord;contradiction.
Qed.
End AguaLFrontSourceConstantRecord.
Print Assumptions AguaLFrontSourceConstantRecord.constant_record.
