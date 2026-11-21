(** The validated quoted natural span determines the exact physical digit
    interval and its unbounded source value, including leading zeroes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontNatLiteralSpan
 AguaLFrontDecimalReadValue AguaLFrontSourceDecimalSlice AguaLFrontSourceNumberSpan Scan ScanCursor ScanCursorWord ScanCursorQuotedNat ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontNatLiteralSpan
 AguaLFrontDecimalReadValue AguaLFrontSourceDecimalSlice AguaLFrontSourceNumberSpan ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatLiteralSpanValue.
Local Opaque U W add sub.
Theorem nat_literal_span_value m a b value:
 Z.of_nat(List.length(bytes m 243))<wordModulus->NatLiteralSpan m a b value->
 exists first count,U a=Z.of_nat first /\U b=Z.of_nat(first+count) /\
 (first+count<=List.length(bytes m 243))%nat /\
 (forall j,(first<=j<first+count)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57) /\
 decimalValue(bytes m 243)first count=Z.of_nat value.
Proof.
 intros Size[start[ending[Run[First Last]]]];subst a b.
 pose proof(ScanCursorQuotedNat.success_bounds _ _ _ _ Run)as Bounds;unfold frontInput in Bounds;rewrite length_map in Bounds.
 unfold ScanCursorQuotedNat.scanQuotedNat in Run.
 destruct(negb(ScanCursor.byteAt(frontInput m)start=?34)%nat);[discriminate|].
 destruct(((ScanCursor.skipDigits(frontInput m)(start+1)=?start+1)||negb(ScanCursor.byteAt(frontInput m)(ScanCursor.skipDigits(frontInput m)(start+1))=?34))%nat)eqn:Closing;[discriminate|].
 injection Run as Value Ending;subst value ending.
 pose proof(proj1(ScanCursor.skip_bounds Scan.isDigit(frontInput m)(start+1)))as Lower.
 change(start+1<=ScanCursor.skipDigits(frontInput m)(start+1))%nat in Lower.
 set(e:=ScanCursor.skipDigits(frontInput m)(start+1))in *.
 assert(Count:(start+1+(e-(start+1))=e)%nat)by lia.
 assert(Digits:forall j,(start+1<=j<e)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57).
 { intros j Inside;pose proof(skip_digits_at(frontInput m)(start+1)j Inside)as Digit.
   unfold Scan.isDigit in Digit;apply andb_true_iff in Digit as[Low High];apply Nat.leb_le in Low,High.
   pose proof(front_input_nth m j)as Byte;rewrite getD_natural in Byte;lia. }
 exists(start+1)%nat,(e-(start+1))%nat;rewrite Count;split.
 - rewrite add_unsigned,(word_constant_value(Z.of_nat start))by lia;change(U(W 1))with 1.
   rewrite Z.mod_small;[lia|lia].
 - split.
   + rewrite sub_unsigned,(word_constant_value(Z.of_nat(e+1)))by lia;change(U(W 1))with 1.
     rewrite Z.mod_small;[lia|lia].
   + split;[lia|split;[exact Digits|]].
     rewrite decimal_source_slice by(rewrite ?Count;first[lia|exact Digits]).
     assert(Length:(e-(start+1))%nat=List.length(Scan.takeWhile Scan.isDigit(skipn(start+1)(frontInput m)))).
     { unfold e,ScanCursor.skipDigits;rewrite ScanCursor.skip_index;lia. }
     rewrite Length,ScanCursorWord.take_prefix;unfold e;rewrite ScanCursorWord.readNatAt_digits,ScanCursor.readNat_zero;reflexivity.
Qed.
End AguaLFrontNatLiteralSpanValue.
Print Assumptions AguaLFrontNatLiteralSpanValue.nat_literal_span_value.
