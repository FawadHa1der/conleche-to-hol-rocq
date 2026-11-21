(** The exact machine numeric declaration payload agrees with the source
    natural field, with the original long-number sentinel kept explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontReadNatValue AguaLFrontSourceSlotNat AguaLFrontSourceRecordReaders AguaLFrontSourcePayloadNatural
 ScanCursorResult ScanCursorObject ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSlotNatCode
 AguaLFrontReadNatValue AguaLFrontSourceSlotNat AguaLFrontSourceRecordReaders AguaLFrontSourcePayloadNatural
 ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclNaturalSource.
Theorem declaration_natural_endpoint m position index value ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 (position<index<=List.length(frontInput m))%nat->
 ScanCursorObjectReaders.natural(frontInput m)index=Success value ending->
 slotNatValue m(W(Z.of_nat position))(W(Z.of_nat index))=W(Z.of_nat ending).
Proof.
 intros Size Bounds Read;rewrite slot_nat_source by exact Size.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite !word_constant_value by lia;rewrite !Nat2Z.id.
 rewrite(number_reader(frontInput m)position index ltac:(lia)),Read;reflexivity.
Qed.
Theorem declaration_natural_payload m position index value ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 (position<index<=List.length(frontInput m))%nat->
 ScanCursorObjectReaders.natural(frontInput m)index=Success value ending->
 NaturalValue(readNatValue m(W(Z.of_nat index))(slotNatValue m(W(Z.of_nat position))(W(Z.of_nat index))))value.
Proof.
 intros Size Bounds Read;rewrite(declaration_natural_endpoint m position index value ending Size Bounds Read).
 exact(natural_payload m position index value ending Size(proj1 Bounds)Read).
Qed.
End AguaLFrontDeclNaturalSource.
Print Assumptions AguaLFrontDeclNaturalSource.declaration_natural_payload.
