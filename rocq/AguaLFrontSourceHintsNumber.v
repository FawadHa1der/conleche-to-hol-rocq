(** Exact source endpoint of the regular-hints numeric tail. Numeric
    payload conversion is irrelevant to this validation endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontHintsNumCode AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd
 AguaLFrontSourceSkip AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords Scan ScanCursor ScanCursorNumber.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontHintsNumCode AguaLFrontSourceNumEnd AguaLFrontSourceKeyEnd
 AguaLFrontSourceSkip AguaLFrontSourceSlotNat AguaLFrontSourceNatListWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHintsNumber.
Definition hintsNumber b i:=let ending:=ScanCursorNumber.numEnd b i in
 if Nat.eqb ending i then O else let last:=ScanCursor.skipWs b ending in
 if Nat.eqb(ScanCursor.byteAt b last)125 then(last+1)%nat else O.
Local Opaque word byte U W B UB add.
Lemma hints_num_end_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 hintsNumEnd m index=W(Z.of_nat(if Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))125
 then(Z.to_nat(U index)+1)%nat else O)).
Proof.
 intro Size;unfold hintsNumEnd;rewrite input_length_word by exact Size.
 set(i:=Z.to_nat(U index));assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 rewrite <-Index,<-Length,natural_ltb.
 assert(Byte:W(UB(getD(B 0)(bytes m 243)(Z.of_nat i)))=W(Z.of_nat(ScanCursor.byteAt(frontInput m)i))).
 { f_equal;unfold ScanCursor.byteAt;symmetry;apply front_input_nth. }
 rewrite Byte;change(W 125)with(W(Z.of_nat 125));rewrite natural_words_eq by(try apply natural_byte_bound;unfold wordModulus;lia).
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;cbn[andb].
 - destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)125);[|reflexivity].
   replace index with(W(Z.of_nat i))at 1 by(rewrite Index;apply W_U).
   rewrite natural_increment;f_equal;f_equal;lia.
 - apply Nat.ltb_ge in Inside;unfold ScanCursor.byteAt;rewrite nth_overflow by exact Inside;reflexivity.
Qed.
Theorem hints_num_source m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 hintsNumValue m index=W(Z.of_nat(hintsNumber(frontInput m)(Z.to_nat(U index)))).
Proof.
 intro Size;unfold hintsNumValue;rewrite num_end_source by exact Size.
 set(b:=frontInput m);set(i:=Z.to_nat(U index));set(e:=ScanCursorNumber.numEnd b i).
 assert(Length:List.length b=List.length(bytes m 243))by(unfold b,frontInput;apply length_map).
 assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 destruct(num_end_bounds b i)as[First Last];fold e in First,Last.
 assert(EndBound:0<=Z.of_nat e<wordModulus).
 { pose proof(U_range index);destruct(Nat.max_spec i(List.length b))as[[Order Max]|[Order Max]];rewrite Max in Last;lia. }
 unfold eqb;rewrite(word_constant_value(Z.of_nat e)EndBound),<-Index,natural_eqb.
 unfold hintsNumber;fold b i e;destruct(Nat.eqb e i)eqn:Empty;[reflexivity|].
 unfold whitespaceClasses;rewrite skip_source by exact Size.
 rewrite(word_constant_value(Z.of_nat e)EndBound),Nat2Z.id.
 rewrite hints_num_end_source by exact Size.
 assert(NextBound:0<=Z.of_nat(ScanCursor.skip Scan.isWs(frontInput m)e)<wordModulus).
 { destruct(ScanCursor.skip_bounds Scan.isWs b e)as[Low High].
   destruct(Nat.max_spec e(List.length b))as[[Order Max]|[Order Max]];rewrite Max in High;fold b;lia. }
 change whitespaceByte with Scan.isWs.
 rewrite(word_constant_value _ NextBound),Nat2Z.id;reflexivity.
Qed.
End AguaLFrontSourceHintsNumber.
Print Assumptions AguaLFrontSourceHintsNumber.hints_num_source.
