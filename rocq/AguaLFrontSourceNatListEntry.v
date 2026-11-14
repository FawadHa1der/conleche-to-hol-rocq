(** Initial bracket handling and complete source count/cursor correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontSourceKeyEnd AguaLFrontSourceNatListModel
 AguaLFrontSourceNatListWords AguaLFrontSourceNatListLoop AguaLFrontSourceNatListReadout
 ScanCursor ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontNatListCode AguaLFrontNatListTotal AguaLFrontSourceKeyEnd AguaLFrontSourceNatListModel
 AguaLFrontSourceNatListWords AguaLFrontSourceNatListLoop AguaLFrontSourceNatListReadout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListEntry.
Definition listSourceEntry fuel b i:=if Nat.eqb(ScanCursor.byteAt b i)91
 then listSourceFuel fuel b(Datatypes.S i)0 true else Some[0%nat;0%nat].
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_model_source fuel m i:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 natListModel fuel m(W(Z.of_nat i))=option_map encodeListWords(listSourceEntry fuel(frontInput m)i).
Proof.
 intros Size Index;assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 unfold natListModel,listSourceEntry;rewrite input_length_word by exact Size;
 rewrite(word_constant_value(Z.of_nat i))by lia;rewrite natural_ltb.
 destruct(Nat.ltb i(List.length(bytes m 243)))eqn:Inside.
 - apply Nat.ltb_lt in Inside;cbn[andb];rewrite <-(front_input_nth m i);fold(ScanCursor.byteAt(frontInput m)i).
   change(W 91)with(W(Z.of_nat 91));rewrite natural_words_eq by(first[apply natural_byte_bound|unfold wordModulus;lia]).
   destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)91);[|reflexivity].
   rewrite natural_increment;change(W 0)with(W(Z.of_nat 0));change(W 1)with(wantWord true).
   apply nat_list_fuel_source;[exact Size|lia|lia].
 - apply Nat.ltb_ge in Inside;cbn[andb];unfold ScanCursor.byteAt;
   rewrite nth_overflow by lia;reflexivity.
Qed.
Theorem nat_list_source_value m i:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 natListValue m(W(Z.of_nat i))=encodeListWords(sourceListWords(ScanCursorNatList.scanNatList(frontInput m)i)).
Proof.
 intros Size Index;pose proof(nat_list_value m(W(Z.of_nat i))Size)as Complete.
 rewrite nat_list_model_source in Complete by assumption.
 unfold listSourceEntry in Complete;unfold ScanCursorNatList.scanNatList.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)91).
 - destruct(listSourceFuel(Datatypes.S(List.length(bytes m 243)))(frontInput m)(Datatypes.S i)0 true)
   as[values|]eqn:Source;cbn[option_map]in Complete;[|discriminate].
   injection Complete as Complete;rewrite <-Complete.
   rewrite(list_source_readout _ _ _ [] _ _ Source).
   unfold ScanCursorNatList.scanNatListLoop;f_equal;f_equal;apply list_enough;
   assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map);lia.
 - cbn[option_map sourceListWords]in *;congruence.
Qed.
End AguaLFrontSourceNatListEntry.
Print Assumptions AguaLFrontSourceNatListEntry.nat_list_source_value.
