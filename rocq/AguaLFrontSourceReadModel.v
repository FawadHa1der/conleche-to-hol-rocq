(** Numeric payload meaning is derived directly from the actual finite
    model. Excluding its sentinel proves the real eighteen-digit limit and
    exact source value; it is not assumed as an input restriction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontSourceDecimalSlice AguaLFrontDecimalIntervals AguaLFrontSourceNumberSpan AguaLFrontSourceSlotNat AguaLArenaHandleBitOps
 Scan ScanCursor ScanCursorWord ScanDecimalWord.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontSourceDecimalSlice AguaLFrontSourceNumberSpan AguaLFrontSourceSlotNat AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceReadModel.
Local Opaque U W UB B word byte.
Theorem read_model_accepted_source fuel m index ending value start count :
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (start+count<=List.length(bytes m 243))%nat ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 readNatModel fuel m index ending=Some value ->
 value<>W 18446744073709551615 ->
 (count<=18)%nat /\ Z.to_nat(U value)=ScanCursorWord.readNatAt(frontInput m)start(start+count).
Proof.
 intros Index Ending Bounds Digits Model Accepted.
 pose proof(read_nat_model_digits fuel m index ending value start count Index Ending Digits Model)as Exact.
 destruct(U(add index(W 18))<?U ending)eqn:Long;[contradiction|].
 assert(Short:(count<=18)%nat).
 { apply Z.ltb_ge in Long;rewrite add_unsigned in Long;change(U(W 18))with 18 in Long.
   pose proof(Z.mod_le(U index+18)wordModulus ltac:(pose proof(U_range index);lia)ltac:(unfold wordModulus;lia));lia. }
 split;[exact Short|].
 rewrite Exact,decimal_source_slice by assumption.
 assert(Word:Z.of_nat(Scan.digitsVal(firstn count(skipn start(frontInput m))) )<wordModulus).
 { rewrite <-decimal_source_slice by assumption.
   apply (proj2(AguaLFrontDecimalIntervals.decimal_value_short(bytes m 243)start count Short Digits)). }
 rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id.
 unfold ScanCursorWord.readNatAt;replace(start+count-start)%nat with count by lia.
 rewrite(proj2(Nat.leb_le count 18)Short),ScanCursorWord.readNat64_slice.
 replace(start+count-start)%nat with count by lia.
 rewrite ScanDecimalWord.short_digits_to_nat.
 - reflexivity.
 - apply source_slice_digits;assumption.
 - rewrite length_firstn;pose proof(Nat.le_min_l count(List.length(skipn start(frontInput m))));lia.
Qed.
Theorem slot_payload_source fuel m position index value:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 numberSlot(frontInput m)position index<>O ->
 readNatModel fuel m(W(Z.of_nat index))(W(Z.of_nat(numberSlot(frontInput m)position index)))=Some value ->
 value<>W 18446744073709551615 ->
 (numberSlot(frontInput m)position index-index<=18)%nat /\
 Z.to_nat(U value)=ScanCursorWord.readNatAt(frontInput m)index(numberSlot(frontInput m)position index).
Proof.
 intros Size Nonzero Model Accepted.
 destruct(number_slot_span m position index Nonzero)as[Bounds Digits].
 set(endpoint:=numberSlot(frontInput m)position index)in *.
 pose proof(read_model_accepted_source fuel m(W(Z.of_nat index))(W(Z.of_nat endpoint))value
 index(endpoint-index)ltac:(rewrite word_constant_value;lia)ltac:(rewrite word_constant_value;lia)
 ltac:(lia)ltac:(intros j Range;apply Digits;lia)Model Accepted)as Result.
 replace(index+(endpoint-index))%nat with endpoint in Result by lia;exact Result.
Qed.
End AguaLFrontSourceReadModel.
Print Assumptions AguaLFrontSourceReadModel.read_model_accepted_source.
Print Assumptions AguaLFrontSourceReadModel.slot_payload_source.
