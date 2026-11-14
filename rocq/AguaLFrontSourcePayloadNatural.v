(** Sentinel-aware numeric payload denotation. A non-sentinel actual stored
    value equals the source natural reader; the eighteen-digit restriction
    is derived from the actual read_nat computation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontReadNatValue
 AguaLFrontSourceReadModel AguaLFrontSourceSlotNat AguaLFrontSourceRecordReaders
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorNumber ScanCursorObjectReaders.
Import X64Words AguaL AguaLFrontInputList AguaLFrontReadNatValue AguaLFrontSourceReadModel
 AguaLFrontSourceSlotNat AguaLFrontSourceRecordReaders AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePayloadNatural.
Definition NaturalValue w n:=w<>W 18446744073709551615 ->Z.to_nat(U w)=n.
Lemma zero_value:NaturalValue(W 0)0%nat.
Proof. intro Nonzero;reflexivity. Qed.
Theorem natural_payload m position index value ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->(position<index)%nat ->
 ScanCursorObjectReaders.natural(frontInput m)index=Success value ending ->
 NaturalValue(readNatValue m(W(Z.of_nat index))(W(Z.of_nat ending)))value.
Proof.
 intros Size Before Read Accepted.
 assert(Slot:numberSlot(frontInput m)position index=ending).
 { rewrite number_reader by exact Before;rewrite Read;reflexivity. }
 assert(Nonzero:ending<>O).
 { unfold ScanCursorObjectReaders.natural in Read.
   destruct(ScanCursorNumber.numEnd(frontInput m)index=?index)%nat eqn:Empty;[discriminate|].
   injection Read as Value End;subst ending;destruct(num_end_bounds(frontInput m)index);lia. }
 pose proof(read_nat_value_model m(W(Z.of_nat index))(W(Z.of_nat ending)))as Model.
 rewrite <-Slot in Model,Accepted|-*.
 pose proof(slot_payload_source _ m position index _ Size ltac:(lia)Model Accepted)as[_ Exact].
 unfold ScanCursorObjectReaders.natural in Read.
 destruct(ScanCursorNumber.numEnd(frontInput m)index=?index)%nat;[discriminate|].
 injection Read as Value End;rewrite Exact,Slot,<-End;exact Value.
Qed.
End AguaLFrontSourcePayloadNatural.
Print Assumptions AguaLFrontSourcePayloadNatural.natural_payload.
