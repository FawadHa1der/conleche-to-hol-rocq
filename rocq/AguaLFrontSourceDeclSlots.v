(** Concrete source slot readers, including arbitrary source payload updates.
    Both cursor equivalence and the bound needed for finite loop simulation
    are derived from the actual scalar and list scanner definitions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclCode AguaLFrontDeclPrimitive
 AguaLFrontSourceDeclReadout AguaLFrontSourceDeclPrimitive AguaLFrontSourceSubEnd AguaLFrontSourceRecordReaders
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclCode AguaLFrontDeclPrimitive
 AguaLFrontSourceDeclReadout AguaLFrontSourceDeclPrimitive AguaLFrontSourceSubEnd AguaLFrontSourceRecordReaders
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclSlots.
Theorem number_slot_source State name m bit(put:nat->State->State):
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 forall position start state,(position<start<=List.length(frontInput m))%nat->
 DeclReaderSource(SlotReader name)(primitiveDeclRead(SlotReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(read(slotOf bit ScanCursorObjectReaders.natural put)(frontInput m)start state))/\
 (readerEnd(read(slotOf bit ScanCursorObjectReaders.natural put)(frontInput m)start state)<=List.length(frontInput m))%nat.
Proof.
 intros Size position start state Bounds;rewrite slot_endpoint.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[apply declaration_number_source;lia|].
 rewrite <-(number_reader(frontInput m)position start ltac:(lia));exact(sub_end_bound(frontInput m)position kName start).
Qed.
Theorem bool_slot_source State name m bit(put:bool->State->State):
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 forall position start state,(position<start<=List.length(frontInput m))%nat->
 DeclReaderSource(BoolReader name)(primitiveDeclRead(BoolReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(read(slotOf bit ScanCursorResult.scanBool put)(frontInput m)start state))/\
 (readerEnd(read(slotOf bit ScanCursorResult.scanBool put)(frontInput m)start state)<=List.length(frontInput m))%nat.
Proof.
 intros Size position start state Bounds;rewrite slot_endpoint.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[apply declaration_bool_source;lia|exact(sub_end_bound(frontInput m)position kNondep start)].
Qed.
Theorem list_slot_source State name m bit(put:list nat->State->State):
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 forall position start state,(position<start<=List.length(frontInput m))%nat->
 DeclReaderSource(ListReader name)(primitiveDeclRead(ListReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(read(slotOf bit ScanCursorNatList.scanNatList put)(frontInput m)start state))/\
 (readerEnd(read(slotOf bit ScanCursorNatList.scanNatList put)(frontInput m)start state)<=List.length(frontInput m))%nat.
Proof.
 intros Size position start state Bounds;rewrite slot_endpoint.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[apply declaration_list_source;lia|exact(sub_end_bound(frontInput m)position kUs start)].
Qed.
End AguaLFrontSourceDeclSlots.
Print Assumptions AguaLFrontSourceDeclSlots.number_slot_source.
