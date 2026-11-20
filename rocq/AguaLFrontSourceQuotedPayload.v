(** Quoted numerals retain their exact source value on the real non-sentinel
    path, including leading zeroes. The digit span comes from the source scan. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontReadNatValue AguaLFrontSourceReadModel AguaLFrontSourceNumberSpan AguaLFrontSourcePayloadNatural
 AguaLFrontSourceNatListWords AguaLFrontSourceBracedWords AguaLFrontSourceQuotedNatBounds
 Scan ScanCursor ScanCursorResult ScanCursorQuotedNat ScanCursorWord.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontReadNatValue AguaLFrontSourceReadModel
 AguaLFrontSourceNumberSpan AguaLFrontSourcePayloadNatural AguaLFrontSourceNatListWords AguaLFrontSourceBracedWords
 AguaLFrontSourceQuotedNatBounds ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceQuotedPayload.
Local Opaque word byte U W UB B readNatValue.
Theorem quoted_payload m i value ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 ScanCursorQuotedNat.scanQuotedNat(frontInput m)i=Success value ending->
 NaturalValue(readNatValue m(add(W(Z.of_nat i))(W 1))(sub(W(Z.of_nat ending))(W 1)))value.
Proof.
 intros Size Read;pose proof(quoted_source_bounds _ _ _ _ Read)as Bounds.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 unfold ScanCursorQuotedNat.scanQuotedNat in Read.
 destruct(negb(Nat.eqb(ScanCursor.byteAt(frontInput m)i)34));[discriminate|].
 destruct(Nat.eqb(ScanCursor.skipDigits(frontInput m)(i+1))(i+1)||
 negb(Nat.eqb(ScanCursor.byteAt(frontInput m)(ScanCursor.skipDigits(frontInput m)(i+1)))34));[discriminate|].
 injection Read as Value Ending;subst value ending.
 replace(ScanCursor.skipDigits(frontInput m)(i+1)+1)%nat with(Datatypes.S(ScanCursor.skipDigits(frontInput m)(i+1)))by lia.
 rewrite natural_increment,natural_decrement by lia.
 replace(Datatypes.S i)with(i+1)%nat by lia.
 set(e:=ScanCursor.skipDigits(frontInput m)(i+1))in *.
 intro Accepted.
 pose proof(read_nat_value_model m(W(Z.of_nat(i+1)))(W(Z.of_nat e)))as Model.
 assert(Digits:forall j,(i+1<=j<e)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57).
 { intros j Range;pose proof(skip_digits_at(frontInput m)(i+1)j Range)as Digit.
   unfold Scan.isDigit in Digit;apply andb_true_iff in Digit as[Low High];apply Nat.leb_le in Low,High.
   pose proof(front_input_nth m j)as Byte;rewrite getD_natural in Byte;lia. }
 pose proof(read_model_accepted_source _ m(W(Z.of_nat(i+1)))(W(Z.of_nat e))_ (i+1)(e-(i+1))
 ltac:(rewrite word_constant_value;lia)ltac:(rewrite word_constant_value;lia)
 ltac:(lia)ltac:(intros j Range;apply Digits;lia)Model Accepted)as[_ Exact].
 replace(i+1+(e-(i+1)))%nat with e in Exact by lia;exact Exact.
Qed.
End AguaLFrontSourceQuotedPayload.
Print Assumptions AguaLFrontSourceQuotedPayload.quoted_payload.
