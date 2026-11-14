(** The opening-brace guard and initialized four-word payload preserve the
    source object's endpoint, with each schema contract discharged separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEndpoint
 AguaLFrontSourceSubEnd ScanTypes ScanCursor ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecord AguaLFrontSourceRecordEndpoint
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordEntryEndpoint.
Theorem source_record_entry_endpoint {State}(fields:Key->option(Slot State))m kind required i(initial:State):
 SlotEndpoints fields m kind ->
 hd(W 0)(sourceRecord m kind required i)=
 W(Z.of_nat(readerEnd(scanObject fields required initial(frontInput m)i))).
Proof.
 intro Slots;unfold sourceRecord,scanObject.
 destruct(i<?List.length(frontInput m))eqn:Inside;cbn[andb].
 - destruct(ScanCursor.byteAt(frontInput m)i=?123);[apply source_record_endpoint;auto;lia|reflexivity].
 - apply Nat.ltb_ge in Inside;unfold ScanCursor.byteAt;rewrite nth_overflow by lia;reflexivity.
Qed.
Lemma map_endpoint {A B}(f:A->B)(r:Result A):readerEnd(mapResult f r)=readerEnd r.
Proof. destruct r;reflexivity. Qed.
End AguaLFrontSourceRecordEntryEndpoint.
Print Assumptions AguaLFrontSourceRecordEntryEndpoint.source_record_entry_endpoint.
