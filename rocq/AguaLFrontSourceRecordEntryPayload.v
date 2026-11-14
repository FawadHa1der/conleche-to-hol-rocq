(** Initialize and preserve a concrete payload relation through the complete
    opening-brace checked source record, including every rejection path. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEndpoint
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceObjectPrefix
 ScanTypes ScanCursor ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEndpoint
 AguaLFrontSourceRecordPayloadRelation AguaLFrontSourceObjectPrefix
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordEntryPayload.
Theorem source_record_entry_payload {State}(fields:Key->option(Slot State))m kind required R i(initial:State):
 SlotEndpoints fields m kind ->SlotPayloads fields m R ->R emptyPayload initial ->
 PayloadResult R(sourceRecord m kind required i)
 (successOnly(scanObject fields required initial(frontInput m)i)).
Proof.
 intros Slots Payloads Related;unfold sourceRecord,scanObject.
 destruct(i<?List.length(frontInput m))eqn:Inside;cbn[andb].
 - destruct(ScanCursor.byteAt(frontInput m)i=?123);[apply source_record_payload;auto;lia|reflexivity].
 - apply Nat.ltb_ge in Inside;unfold ScanCursor.byteAt;rewrite nth_overflow by lia;reflexivity.
Qed.
End AguaLFrontSourceRecordEntryPayload.
Print Assumptions AguaLFrontSourceRecordEntryPayload.source_record_entry_payload.
