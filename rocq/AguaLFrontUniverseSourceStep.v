(** Natural cursor interpretation of original ls_put. Decimal IDs still
    pass through the actual packed/scalar word reader and its sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemoLayout
 AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontSourceNatListWords AguaLFrontSourceKeyInput AguaLFrontSourceNumEnd
 AguaLFrontNumEndCode AguaLFrontSourceSlotNat AguaLFrontReadNatValue AguaLFrontSourceReadModel
 AguaLFrontIdLookup AguaLFrontNatIds AguaLFrontUniverseReadModel Scan ScanCursor ScanCursorNumber ScanCursorWord.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemoLayout
 AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontSourceNatListWords AguaLFrontSourceKeyInput AguaLFrontSourceNumEnd
 AguaLFrontNumEndCode AguaLFrontSourceSlotNat AguaLFrontReadNatValue AguaLFrontSourceReadModel
 AguaLFrontIdLookup AguaLFrontNatIds AguaLFrontUniverseReadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniverseSourceStep.
Definition universeNaturalNext m i:=
 if Nat.leb(List.length(frontInput m))i then Some UniverseReadDone else
 let c:=ScanCursor.byteAt(frontInput m)i in
 if Nat.eqb c 93 then Some UniverseReadDone else
 if Scan.isDigit c then
 let ending:=ScanCursorNumber.numEnd(frontInput m)i in
 if Nat.leb ending i then Some UniverseReadDone else
 let id:=readNatValue m(W(Z.of_nat i))(W(Z.of_nat ending))in
 if eqb id(W 18446744073709551615)then None else
 match frontIdLookup 65(W 71)(MemoSchema 73(W 66))m id with
 |None=>None|Some value=>Some(UniverseReadEmit(W(Z.of_nat ending))id value)end
 else Some(UniverseReadSkip(W(Z.of_nat(Datatypes.S i)))).
Local Opaque U W add eqb readNatValue frontIdLookup.
Theorem universe_read_next_source m i:
 Z.of_nat(List.length(bytes m 243))<wordModulus->Z.of_nat i<wordModulus->
 universeReadNext m(W(Z.of_nat i))=universeNaturalNext m i.
Proof.
 intros Size Index;assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 unfold universeReadNext,universeNaturalNext.
 rewrite input_length_word by exact Size;rewrite(word_constant_value(Z.of_nat i))by lia.
 rewrite natural_leb,<-Length;destruct(Nat.leb(List.length(frontInput m))i);[reflexivity|].
 rewrite <-(front_input_nth m i);fold(ScanCursor.byteAt(frontInput m)i).
 set(c:=ScanCursor.byteAt(frontInput m)i).
 assert(Byte:Z.of_nat c<wordModulus)by apply natural_byte_bound.
 change(W 93)with(W(Z.of_nat 93));rewrite natural_words_eq by(unfold wordModulus in *;lia).
 destruct(Nat.eqb c 93);[reflexivity|].
 rewrite(word_constant_value(Z.of_nat c))by lia.
 change(U(W 48))with(Z.of_nat 48);change(U(W 57))with(Z.of_nat 57);rewrite !natural_leb.
 unfold Scan.isDigit;fold c;destruct(Nat.leb 48 c&&Nat.leb c 57);[|rewrite natural_increment;reflexivity].
 rewrite num_end_source by exact Size;rewrite(word_constant_value(Z.of_nat i))by lia;rewrite Nat2Z.id.
 set(e:=ScanCursorNumber.numEnd(frontInput m)i).
 pose proof(num_end_bounds(frontInput m)i)as[Low High];fold e in Low,High.
 assert(Bound:Z.of_nat e<wordModulus)by(rewrite Length in High;destruct(Nat.max_spec i(List.length(bytes m 243)))as[[Order Max]|[Order Max]];rewrite Max in High;lia).
 rewrite(word_constant_value(Z.of_nat e))by lia;rewrite natural_leb;reflexivity.
Qed.
Theorem universe_read_number_value m i ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->ending=ScanCursorNumber.numEnd(frontInput m)i->(i<ending)%nat->
 readNatValue m(W(Z.of_nat i))(W(Z.of_nat ending))<>W 18446744073709551615->
 wordId(readNatValue m(W(Z.of_nat i))(W(Z.of_nat ending)))=ScanCursorWord.readNatAt(frontInput m)i ending.
Proof.
 intros Size End Progress Allowed.
 assert(Slot:numberSlot(frontInput m)i i=ending).
 { unfold numberSlot;rewrite <-End,(proj2(Nat.eqb_neq ending i)ltac:(lia)),(proj2(Nat.ltb_lt i ending)Progress);reflexivity. }
 assert(Nonzero:numberSlot(frontInput m)i i<>O)by(rewrite Slot;lia).
 pose proof(slot_payload_source (Datatypes.S(Z.to_nat(U(W(Z.of_nat ending))-U(W(Z.of_nat i))))) m i i(readNatValue m(W(Z.of_nat i))(W(Z.of_nat ending)))Size Nonzero)as Exact.
 rewrite Slot in Exact;destruct(Exact(read_nat_value_model m(W(Z.of_nat i))(W(Z.of_nat ending)))Allowed)as[Short Value].
 exact Value.
Qed.
End AguaLFrontUniverseSourceStep.
Print Assumptions AguaLFrontUniverseSourceStep.universe_read_next_source.
Print Assumptions AguaLFrontUniverseSourceStep.universe_read_number_value.
