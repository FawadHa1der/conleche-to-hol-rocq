(** Exact physical/source list transition. The number counter cannot wrap
    because it is bounded by the consumed cursor, and source progress follows
    from the already proved decimal scanner bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontNatListCode AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords
 AguaLFrontSourceKeyEnd AguaLFrontSourceNumEnd AguaLFrontSourceSlotNat Scan ScanCursor ScanCursorNumber.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontHasEscapeSlice AguaLFrontNatListCode AguaLFrontSourceNatListModel AguaLFrontSourceNatListWords
 AguaLFrontSourceKeyEnd AguaLFrontSourceNumEnd AguaLFrontSourceSlotNat.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListStep.
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_next_source m i count want:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->(count<=i)%nat ->
 natListNext m(W(Z.of_nat i))(W(Z.of_nat count))(wantWord want)=
 encodeListStep(listSourceNext(frontInput m)i count want).
Proof.
 intros Size Index Count;assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 unfold natListNext,listSourceNext;rewrite input_length_word by exact Size.
 rewrite(word_constant_value(Z.of_nat i))by lia.
 rewrite natural_ltb,Length.
 destruct(Nat.ltb i(List.length(bytes m 243)))eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
 rewrite <-(front_input_nth m i);fold(ScanCursor.byteAt(frontInput m)i).
 set(c:=ScanCursor.byteAt(frontInput m)i).
 assert(Byte:Z.of_nat c<wordModulus)by apply natural_byte_bound.
 change(W 32)with(W(Z.of_nat 32));change(W 9)with(W(Z.of_nat 9));change(W 13)with(W(Z.of_nat 13));
 change(W 93)with(W(Z.of_nat 93));change(W 44)with(W(Z.of_nat 44));change(W 0)with(W(Z.of_nat 0)).
 repeat rewrite natural_words_eq by(unfold wordModulus in *;lia).
 rewrite want_word_nonzero.
 unfold Scan.isWs;fold c;rewrite <-orb_assoc.
 destruct(Nat.eqb c 32||(Nat.eqb c 9||Nat.eqb c 13)).
 - cbn[encodeListStep];rewrite natural_increment;reflexivity.
 - destruct(Nat.eqb c 93).
   + destruct(want&&negb(Nat.eqb count 0));cbn[encodeListStep encodeListWords map];
     rewrite ?natural_increment;reflexivity.
   + destruct(Nat.eqb c 44).
     * destruct want;cbn[encodeListStep encodeListWords map wantWord];rewrite ?natural_increment;reflexivity.
     * rewrite(word_constant_value(Z.of_nat c))by lia.
       change(U(W 48))with(Z.of_nat 48);change(U(W 57))with(Z.of_nat 57).
       rewrite !natural_leb;unfold Scan.isDigit;fold c.
       destruct(Nat.leb 48 c&&Nat.leb c 57);[|reflexivity].
       unfold natListNumberNext;rewrite want_word_zero;destruct want;cbn[negb];[|reflexivity].
       rewrite num_end_source by exact Size;rewrite(word_constant_value(Z.of_nat i))by lia;rewrite Nat2Z.id.
       set(e:=ScanCursorNumber.numEnd(frontInput m)i).
       pose proof(num_end_bounds(frontInput m)i)as Bounds;fold e in Bounds;rewrite Nat.max_r in Bounds by lia.
       rewrite natural_words_eq by lia.
       destruct(Nat.eqb e i)eqn:Empty;[reflexivity|].
       apply Nat.eqb_neq in Empty;assert(Progress:Nat.ltb i e=true)by(apply Nat.ltb_lt;lia).
       rewrite Progress;cbn[encodeListStep wantWord];rewrite natural_increment;reflexivity.
Qed.
End AguaLFrontSourceNatListStep.
Print Assumptions AguaLFrontSourceNatListStep.nat_list_next_source.
