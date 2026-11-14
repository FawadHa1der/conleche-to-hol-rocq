(** Exact physical body endpoints recovered from the nonzero scanner
    cursor. No caller-supplied string body or decoded-output witness is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontSourceScanStringBounds AguaLFrontSourceScanStringReadout AguaLFrontSourceStringBody
  Scan ScanTypes ScanCursorResult ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontSourceScanStringBounds AguaLFrontSourceScanStringReadout AguaLFrontSourceStringBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringInterval.
Local Opaque word byte U W add sub.
Theorem source_string_interval m index cursor :
  Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
  cursor=sourceScanString m index -> cursor<>W 0 ->
  exists output,
    Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput m))=ScanTypes.ok output(skipn(Z.to_nat(U cursor))(frontInput m)) /\
    Scan.unescape(frontRemaining m(sub cursor(W 1))(add index(W 1)))=Some output /\
    Scan.validUTF8 output=true /\ U index+1<=U(sub cursor(W 1))<Z.of_nat(List.length(bytes m 243)).
Proof.
  intros Size Value Nonzero;unfold sourceScanString,stringReadout in Value.
  destruct(ScanFastString.scanString(frontInput m)(Z.to_nat(U index)))as[output next|tag position]eqn:Parsed;[|contradiction].
  destruct(source_string_body _ _ _ _ Parsed)as[ending[Next[Start[End[Decoded Valid]]]]].
  assert(InputLength:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply map_length).
  rewrite InputLength in End.
  assert(Index:U index<Z.of_nat(List.length(bytes m 243)))by(pose proof(U_range index);lia).
  assert(Cursor:U cursor=Z.of_nat next)by(rewrite Value;apply word_constant_value;lia).
  assert(Ending:sub cursor(W 1)=W(Z.of_nat ending)).
  { apply U_injective;rewrite sub_unsigned,Cursor;change(U(W 1))with 1.
    rewrite word_constant_value by lia;rewrite Z.mod_small by lia;lia. }
  assert(EndU:U(sub cursor(W 1))=Z.of_nat ending)by(rewrite Ending;apply word_constant_value;lia).
  assert(StartNat:Z.to_nat(U(add index(W 1)))=(Z.to_nat(U index)+1)%nat).
  { rewrite(string_start_unsigned m index Index ltac:(lia));pose proof(U_range index);lia. }
  exists output;split.
  - pose proof(ScanFastString.refines(frontInput m)(Z.to_nat(U index)))as Source;rewrite Parsed in Source;
      cbn[ScanCursorResult.erase]in Source;rewrite Cursor,Nat2Z.id;symmetry;exact Source.
  - split.
    + rewrite string_body_slice,EndU,Nat2Z.id,StartNat;exact Decoded.
    + split;[exact Valid|rewrite EndU;pose proof(U_range index);lia].
Qed.
Print Assumptions source_string_interval.
End AguaLFrontSourceStringInterval.
