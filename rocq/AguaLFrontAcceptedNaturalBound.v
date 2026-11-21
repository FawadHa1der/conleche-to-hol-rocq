(** Successful non-sentinel numeric reads have at most eighteen decimal
    digits. The resulting bound is derived from the actual reader and
    source span, rather than imposed on an arbitrary word payload. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontReadNatValue AguaLFrontSourceReadModel
 AguaLFrontSourceNumberSpan AguaLFrontSourceSlotNat AguaLFrontSourceRecordReaders AguaLFrontSlotNatCode
 AguaLFrontDecimalIntervals AguaLFrontDeclNaturalSource ScanCursorResult ScanCursorNumber ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontReadNatExecution AguaLFrontReadNatDigits AguaLFrontReadNatValue AguaLFrontSourceReadModel
 AguaLFrontSourceNumberSpan AguaLFrontSourceSlotNat AguaLFrontSourceRecordReaders AguaLFrontSlotNatCode
 AguaLFrontDecimalIntervals AguaLFrontDeclNaturalSource ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontAcceptedNaturalBound.
Local Opaque U W UB B word byte.
Theorem model fuel m index ending value start count:
 U index=Z.of_nat start->U ending=Z.of_nat(start+count)->
 (start+count<=List.length(bytes m 243))%nat->
 (forall j,(start<=j<start+count)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57)->
 readNatModel fuel m index ending=Some value->value<>W 18446744073709551615->
 0<=U value<1000000000000000000.
Proof.
 intros Index Ending Bounds Digits Model Accepted.
 pose proof(proj1(read_model_accepted_source fuel m index ending value start count Index Ending Bounds Digits Model Accepted))as Short.
 pose proof(read_nat_model_digits fuel m index ending value start count Index Ending Digits Model)as Exact.
 destruct(U(add index(W 18))<?U ending);[contradiction|].
 pose proof(decimal_value_bound(bytes m 243)start count Digits)as ValueBound.
 pose proof(decimal_value_short(bytes m 243)start count Short Digits)as WordBound.
 assert(Power:10^Z.of_nat count<=1000000000000000000).
 { change(10^Z.of_nat count<=10^18);apply Z.pow_le_mono_r;lia. }
 rewrite Exact,word_constant_value by exact WordBound;lia.
Qed.
Theorem slot fuel m position index value:
 Z.of_nat(List.length(bytes m 243))<wordModulus->numberSlot(frontInput m)position index<>O->
 readNatModel fuel m(W(Z.of_nat index))(W(Z.of_nat(numberSlot(frontInput m)position index)))=Some value->
 value<>W 18446744073709551615->0<=U value<1000000000000000000.
Proof.
 intros Size Nonzero Model Accepted;destruct(number_slot_span m position index Nonzero)as[Bounds Digits].
 set(endpoint:=numberSlot(frontInput m)position index)in *.
 exact(model fuel m(W(Z.of_nat index))(W(Z.of_nat endpoint))value index(endpoint-index)
  ltac:(rewrite word_constant_value;lia)ltac:(rewrite word_constant_value;lia)
  ltac:(lia)ltac:(intros j Range;apply Digits;lia)Model Accepted).
Qed.
Theorem natural m position index value ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 (position<index<=List.length(frontInput m))%nat->
 ScanCursorObjectReaders.natural(frontInput m)index=Success value ending->
 readNatValue m(W(Z.of_nat index))(slotNatValue m(W(Z.of_nat position))(W(Z.of_nat index)))<>W 18446744073709551615->
 Z.of_nat value<1000000000000000000.
Proof.
 intros Size Bounds Parsed Accepted.
 pose proof(declaration_natural_payload m position index value ending Size Bounds Parsed Accepted)as Meaning.
 assert(Slot:numberSlot(frontInput m)position index=ending).
 { rewrite number_reader by lia;rewrite Parsed;reflexivity. }
 assert(Nonzero:ending<>O).
 { unfold ScanCursorObjectReaders.natural in Parsed;destruct(ScanCursorNumber.numEnd(frontInput m)index=?index)%nat eqn:Empty;[discriminate|].
   injection Parsed as Value End;subst ending;destruct(num_end_bounds(frontInput m)index);lia. }
 rewrite(declaration_natural_endpoint m position index value ending Size Bounds Parsed)in Accepted,Meaning.
 pose proof(read_nat_value_model m(W(Z.of_nat index))(W(Z.of_nat ending)))as Model.
 rewrite<-Slot in Model,Accepted,Meaning.
 pose proof(slot _ m position index _ Size ltac:(congruence)Model Accepted)as Bound.
 rewrite<-Meaning,Z2Nat.id by apply U_range;lia.
Qed.
End AguaLFrontAcceptedNaturalBound.
Print Assumptions AguaLFrontAcceptedNaturalBound.natural.
