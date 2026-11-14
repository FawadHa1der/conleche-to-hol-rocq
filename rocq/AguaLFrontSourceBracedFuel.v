(** The physical word loop agrees with the source natural loop while the
    current depth plus the remaining input fits in one machine word.
    This invariant is preserved by every recursive branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords AguaLFrontBracedWordModel
 AguaLFrontSourceBracedWords ScanCursor ScanCursorStringEnd ScanCursorBraced.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords AguaLFrontBracedWordModel AguaLFrontSourceBracedWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceBracedFuel.
Local Opaque word byte U W add sub eqb.
Theorem braced_word_source fuel m i depth:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 Z.of_nat depth+Z.of_nat(List.length(bytes m 243)-i)<wordModulus ->
 bracedWordFuel fuel m(W(Z.of_nat i))(W(Z.of_nat depth))=
 W(Z.of_nat(ScanCursorBraced.skipFuel fuel(frontInput m)i depth)).
Proof.
 revert i depth;induction fuel as[|fuel IH];intros i depth Size Index Depth;[reflexivity|].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 cbn[bracedWordFuel ScanCursorBraced.skipFuel].
 rewrite(word_constant_value(Z.of_nat i))by lia;rewrite input_length_word by exact Size.
 rewrite <-Length,natural_ltb.
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
 assert(Byte:W(UB(getD(B 0)(bytes m 243)(Z.of_nat i)))=W(Z.of_nat(ScanCursor.byteAt(frontInput m)i))).
 { f_equal;unfold ScanCursor.byteAt;symmetry;apply front_input_nth. }
 rewrite Byte.
 change(W 34)with(W(Z.of_nat 34));rewrite natural_words_eq by(try apply natural_byte_bound;unfold wordModulus;lia).
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)34).
 - rewrite natural_increment,braced_close_source by exact Size.
   rewrite(word_constant_value(Z.of_nat(Datatypes.S i)))by lia;rewrite Nat2Z.id.
   replace(Datatypes.S i)with(i+1)%nat by lia.
   set(e:=ScanCursorStringEnd.strClose(frontInput m)(i+1)).
   assert(EndBound:Z.of_nat e<wordModulus).
   { destruct(Nat.eq_dec e 0)as[Zero|Nonzero];[subst e;unfold wordModulus;lia|].
     pose proof(ScanCursorStringEnd.strClose_bounds(frontInput m)(i+1)Nonzero);fold e in H;lia. }
   change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
   destruct(Nat.eqb e 0)eqn:Zero;[reflexivity|].
   apply Nat.eqb_neq in Zero;destruct(ScanCursorStringEnd.strClose_bounds(frontInput m)(i+1)Zero)as[First Last];fold e in First,Last.
   rewrite(proj2(Nat.ltb_lt i(e+1))ltac:(lia)),natural_increment.
   replace(Datatypes.S e)with(e+1)%nat by lia;apply IH;lia.
 - change(W 10)with(W(Z.of_nat 10));rewrite natural_words_eq by(try apply natural_byte_bound;unfold wordModulus;lia).
   destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)10);[reflexivity|].
   change(W 123)with(W(Z.of_nat 123));change(W 91)with(W(Z.of_nat 91)).
   rewrite !natural_words_eq by(try apply natural_byte_bound;unfold wordModulus;lia).
   destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)123||Nat.eqb(ScanCursor.byteAt(frontInput m)i)91).
   + rewrite !natural_increment;replace(Datatypes.S i)with(i+1)%nat by lia;
     replace(Datatypes.S depth)with(depth+1)%nat by lia;apply IH;lia.
   + change(W 125)with(W(Z.of_nat 125));change(W 93)with(W(Z.of_nat 93)).
     rewrite !natural_words_eq by(try apply natural_byte_bound;unfold wordModulus;lia).
     destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)125||Nat.eqb(ScanCursor.byteAt(frontInput m)i)93).
     * change(W 0)with(W(Z.of_nat 0));rewrite natural_words_eq by(unfold wordModulus in *;lia).
       destruct depth as[|depth];cbn[Nat.eqb];rewrite natural_increment;replace(Datatypes.S i)with(i+1)%nat by lia.
       -- reflexivity.
       -- rewrite natural_decrement by lia;apply IH;lia.
     * rewrite natural_increment;replace(Datatypes.S i)with(i+1)%nat by lia;apply IH;lia.
Qed.
End AguaLFrontSourceBracedFuel.
Print Assumptions AguaLFrontSourceBracedFuel.braced_word_source.
