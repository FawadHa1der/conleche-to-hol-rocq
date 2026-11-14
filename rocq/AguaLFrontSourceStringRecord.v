(** Complete string-name record denotation and its exact raw input span.
    Required-key checking establishes the string read actually occurred. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEntrySeenPayload
 AguaLFrontSourceRecordSeenPayload AguaLFrontSourceObjectPrefix AguaLFrontSourceRecordSchemas
 AguaLFrontSourceStringPayload AguaLFrontSourceRecordPresence AguaLFrontSourcePayloadNatural
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorStrName.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordClose
 AguaLFrontSourceRecord AguaLFrontSourceRecordEntrySeenPayload AguaLFrontSourceRecordSeenPayload
 AguaLFrontSourceObjectPrefix AguaLFrontSourceStringPayload AguaLFrontSourceRecordPresence
 AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringRecord.
Theorem string_record m i endpoint pre first last spare:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kStr 3 i=[endpoint;pre;first;last;spare] ->
 endpoint<>W 0 ->pre<>W 18446744073709551615 ->
 exists text ending,ScanCursorStrName.scanStrName(frontInput m)i=
  Success(NRStr(Z.to_nat(U pre))text)ending /\ endpoint=W(Z.of_nat ending)/\StringSpan m first last text.
Proof.
 intros Size Record Nonzero Pre.
 pose proof(source_record_entry_seen_payload ScanCursorStrName.fields m kStr 3(StrPayload m)i(0%nat,[])
  (AguaLFrontSourceRecordSchemas.string_name m)(string_payloads m Size)(initial m))as Related.
 rewrite Record in Related;rewrite ScanCursorStrName.generic.
 destruct(scanObject ScanCursorStrName.fields 3(0%nat,[])(frontInput m)i)as[[prefix text]ending|tag errorPosition]eqn:Read.
 - cbn[successOnly SeenPayloadResult]in Related;destruct Related as[seen[o[Required[Values Related]]]].
   unfold payloadWords in Values;injection Values as Endpoint PreWord FirstWord LastWord Spare.
   destruct Related as[PreValue Span];cbn[fst snd]in PreValue,Span.
   specialize(Span(required_three seen Required));rewrite PreWord in Pre|-*;rewrite FirstWord,LastWord.
   exists text,ending;repeat split;try assumption.
   cbn[mapResult ScanCursorStrName.finish fst snd];rewrite(PreValue Pre);reflexivity.
 - cbn[successOnly SeenPayloadResult]in Related;unfold subRecordError in Related.
   injection Related as Endpoint PreWord FirstWord LastWord Spare;contradiction.
Qed.
End AguaLFrontSourceStringRecord.
Print Assumptions AguaLFrontSourceStringRecord.string_record.
