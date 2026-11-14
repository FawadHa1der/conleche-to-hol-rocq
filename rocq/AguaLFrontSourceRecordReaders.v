(** Endpoint agreements for the actual source slot readers. Numeric slot
    validation agrees even when its later machine payload read is sentinel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorNumber ScanCursorObject
 ScanCursorObjectReaders ScanCursorBinderInfo AguaLFrontSourceSlotNat AguaLFrontSourceSubEnd.
Import ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceSlotNat AguaLFrontSourceSubEnd.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordReaders.
Lemma slot_endpoint {State A} bit scan(update:A->State->State)b i state:
 readerEnd(read(slotOf bit scan update)b i state)=readerEnd(scan b i).
Proof. unfold slotOf;cbn[read];destruct(scan b i);reflexivity. Qed.
Theorem number_reader b position value:position<value ->
 numberSlot b position value=readerEnd(ScanCursorObjectReaders.natural b value).
Proof.
 intro Before;unfold numberSlot,ScanCursorObjectReaders.natural.
 destruct(ScanCursorNumber.numEnd b value=?value)eqn:Empty;[reflexivity|].
 destruct(num_end_bounds b value)as[Low High].
 assert(Progress:(position<?ScanCursorNumber.numEnd b value)=true)by(apply Nat.ltb_lt;lia).
 rewrite Progress;reflexivity.
Qed.
Theorem binder_reader b value:
 ScanCursorBinderInfo.scanBinderInfo b value=readerEnd(ScanCursorBinderInfo.result b value).
Proof.
 unfold ScanCursorBinderInfo.result;destruct(ScanCursorBinderInfo.scanBinderInfo b value=?0)eqn:Zero;
 [apply Nat.eqb_eq in Zero;exact Zero|reflexivity].
Qed.
End AguaLFrontSourceRecordReaders.
Print Assumptions AguaLFrontSourceRecordReaders.number_reader.
