(** Discharge the declaration-reader interface with the actual source
    numeric, Boolean and natural-list parsers, including malformed inputs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclReadState AguaLFrontDeclPrimitive AguaLFrontSourceDeclReadout
 AguaLFrontSourceSlotNat AguaLFrontSourceBool AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult
 AguaLFrontSourceSubEnd AguaLFrontSourceRecordReaders AguaLFrontSourceNatListWords
 ScanTypes ScanCursorResult ScanCursorObjectReaders ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclReadState AguaLFrontDeclPrimitive AguaLFrontSourceDeclReadout
 AguaLFrontSourceSlotNat AguaLFrontSourceBool AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult
 AguaLFrontSourceSubEnd AguaLFrontSourceRecordReaders AguaLFrontSourceNatListWords ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclPrimitive.
Local Opaque word byte U W eqb.
Theorem declaration_number_source name m position start:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat start<wordModulus->(position<start)%nat->
 DeclReaderSource(SlotReader name)(primitiveDeclRead(SlotReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(ScanCursorObjectReaders.natural(frontInput m)start)).
Proof.
 intros Size Start Before;rewrite <-(number_reader(frontInput m)position start Before).
 pose proof(slot_nat_source m(W(Z.of_nat position))(W(Z.of_nat start))Size)as Reader.
 rewrite !word_constant_value in Reader by lia;rewrite !Nat2Z.id in Reader.
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply map_length).
 pose proof(sub_end_bound(frontInput m)position kName start)as Bound.
 change(numberSlot(frontInput m)position start<=List.length(frontInput m))%nat in Bound.
 constructor.
 - unfold declReadSuccess,declReadRejected;cbn[declReaderProgress primitiveDeclRead readEnd];rewrite Bool.andb_true_r.
   change(negb(eqb(AguaLFrontSlotNatCode.AguaLFrontSlotNatCode.slotNatValue m(W(Z.of_nat position))(W(Z.of_nat start)))(W 0))=
   Nat.ltb position(numberSlot(frontInput m)position start)).
   rewrite Reader;change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
   destruct(Nat.eqb(numberSlot(frontInput m)position start)0)eqn:Zero;cbn[negb].
   + apply Nat.eqb_eq in Zero;rewrite Zero;reflexivity.
   + apply Nat.eqb_neq in Zero;destruct(number_slot_parsed(frontInput m)position start Zero)as[Progress Parsed].
     symmetry;apply Nat.ltb_lt;exact Progress.
 - intros;exact Reader.
Qed.
Theorem declaration_list_source name m position start:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat position<wordModulus->Z.of_nat start<wordModulus->
 DeclReaderSource(ListReader name)(primitiveDeclRead(ListReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(ScanCursorNatList.scanNatList(frontInput m)start)).
Proof.
 intros Size Position Start;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply map_length).
 pose proof(sub_end_bound(frontInput m)position kUs start)as Bound.
 apply endpoint_reader_source;[exact I|exact Position|cbn[subEnd]in Bound;lia|].
 cbn[primitiveDeclRead readEnd];rewrite nat_list_source by exact Size;
 rewrite word_constant_value by lia;rewrite Nat2Z.id.
 unfold sourceListWords,encodeListWords,readerEnd;destruct(ScanCursorNatList.scanNatList(frontInput m)start);reflexivity.
Qed.
Theorem declaration_bool_source name m position start:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat position<wordModulus->Z.of_nat start<wordModulus->
 DeclReaderSource(BoolReader name)(primitiveDeclRead(BoolReader name)m(W(Z.of_nat position))(W(Z.of_nat start)))
 position(readerEnd(ScanCursorResult.scanBool(frontInput m)start)).
Proof.
 intros Size Position Start;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply map_length).
 unfold primitiveDeclRead;rewrite bool_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id.
 unfold boolSourceWords,readerEnd;destruct(ScanCursorResult.scanBool(frontInput m)start)as[flag endpoint|tag error]eqn:Read.
 - destruct(ScanCursorResult.scanBool_bounds(frontInput m)start flag endpoint Read)as[Progress Bound].
   constructor;[|intros;reflexivity].
   unfold declReadSuccess,declReadRejected;cbn[declReaderProgress readFlag readEnd nth].
   change(eqb(W 1)(W 0))with false;cbn[negb andb];rewrite !word_constant_value by lia;rewrite natural_leb.
   destruct(Nat.leb endpoint position)eqn:Before;destruct(Nat.ltb position endpoint)eqn:After;cbn[negb];try reflexivity;
   apply Nat.leb_le in Before||apply Nat.leb_gt in Before;apply Nat.ltb_lt in After||apply Nat.ltb_ge in After;lia.
 - constructor;[reflexivity|intros;lia].
Qed.
End AguaLFrontSourceDeclPrimitive.
Print Assumptions AguaLFrontSourceDeclPrimitive.declaration_number_source.
Print Assumptions AguaLFrontSourceDeclPrimitive.declaration_list_source.
Print Assumptions AguaLFrontSourceDeclPrimitive.declaration_bool_source.
