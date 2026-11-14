(** The physical sub_val result is the word encoding of the natural source
    endpoint. Successful endpoints lie in the real input, so this encoding
    neither wraps nor turns a successful result into the zero sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubEnd AguaLFrontSourceSubVal AguaLFrontSourceSubValBool AguaLFrontSourceSubValList
 AguaLFrontSourceScanStringReadout ScanTypes ScanCursorResult ScanCursorNatList ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubEnd AguaLFrontSourceSubVal AguaLFrontSourceSubValBool AguaLFrontSourceSubValList
 AguaLFrontSourceScanStringReadout ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubEndWords.
Theorem sub_end_words m position key value:
 Z.of_nat position<wordModulus ->Z.of_nat value<wordModulus ->
 subValSource m(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))=
 W(Z.of_nat(subEnd(frontInput m)position key value)).
Proof.
 intros Position Value;unfold subValSource.
 rewrite !word_constant_value by lia;rewrite !Nat2Z.id.
 destruct key;cbn[keyCode subEnd];try reflexivity.
 - unfold boolSourceEnd,readerEnd;destruct(ScanCursorResult.scanBool(frontInput m)value);reflexivity.
 - unfold sourceScanString,stringReadout,readerEnd;rewrite word_constant_value by lia;rewrite Nat2Z.id.
   destruct(ScanFastString.scanString(frontInput m)value);reflexivity.
 - unfold sourceListEnd,readerEnd;destruct(ScanCursorNatList.scanNatList(frontInput m)value);reflexivity.
Qed.
Theorem sub_end_unsigned m position key value:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->Z.of_nat position<wordModulus ->Z.of_nat value<wordModulus ->
 U(subValSource m(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat value)))=
 Z.of_nat(subEnd(frontInput m)position key value).
Proof.
 intros Size Position Value;rewrite sub_end_words by assumption;apply word_constant_value.
 pose proof(sub_end_bound(frontInput m)position key value).
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply map_length);lia.
Qed.
Theorem sub_end_nonzero m position key value:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->Z.of_nat position<wordModulus ->Z.of_nat value<wordModulus ->
 (subValSource m(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))<>W 0 <->
 subEnd(frontInput m)position key value<>O).
Proof.
 intros Size Position Value;split.
 - intros Nonzero Zero;apply Nonzero;rewrite sub_end_words by assumption;rewrite Zero;reflexivity.
 - intros Nonzero Zero;apply Nonzero;pose proof(f_equal U Zero)as Same;
   rewrite sub_end_unsigned in Same by assumption;change(U(W 0))with 0 in Same;lia.
Qed.
End AguaLFrontSourceSubEndWords.
Print Assumptions AguaLFrontSourceSubEndWords.sub_end_unsigned.
Print Assumptions AguaLFrontSourceSubEndWords.sub_end_nonzero.
