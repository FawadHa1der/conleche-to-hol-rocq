(** Concrete source literal readers, their exact machine endpoint and the
    physical bounds needed by line_rec. Numeric conversion stays separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNat AguaLFrontSourceScanStringReadout
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceSubEnd AguaLFrontSourceDeclPrimitiveValues
 ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorPayload ScanCursorQuotedNat ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontQuotedNatCode AguaLFrontSourceQuotedNat AguaLFrontSourceScanStringReadout
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceSubEnd AguaLFrontSourceDeclPrimitiveValues ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineLiteralReaders.
Definition LineLiteralKey key:=key=kNatVal\/key=kStrVal.
Definition lineLiteralParse key b i:=match key with
 |kNatVal=>ScanCursorObject.mapResult(fun n=>LPExpr(ERNatVal n))(ScanCursorQuotedNat.scanQuotedNat b i)
 |kStrVal=>ScanCursorObject.mapResult(fun value=>LPExpr(ERStrVal value))(ScanFastString.scanString b i)
 |_=>Failure unknownKey i end.
Definition literalWordEnd m key start:=if eqb(W(Z.of_nat(keyCode key)))(W 35)
 then quotedNatValue m(W(Z.of_nat start))else sourceScanString m(W(Z.of_nat start)).
Lemma line_literal_field_shape b position key start kind index pl:LineLiteralKey key->
 lineSourceField ScanCursorPayload.readers b position key start kind index pl=
 if negb(isAbsent pl)then LineSourceDone else
 match lineLiteralParse key b start with
 |Failure _ _=>LineSourceDone
 |Success payload endpoint=>if Nat.ltb position endpoint then LineSourceMore endpoint kind index payload else LineSourceDone end.
Proof. intros[Key|Key];subst key;reflexivity. Qed.
Lemma literal_parse_bounds b key i payload endpoint:LineLiteralKey key->
 lineLiteralParse key b i=Success payload endpoint->
 (i<endpoint<=List.length b)%nat/\linePayloadKind payload=3%nat.
Proof.
 intros[Key|Key];subst key;unfold lineLiteralParse.
 - destruct(ScanCursorQuotedNat.scanQuotedNat b i)as[value ending|tag error]eqn:Read;
   intro Run;inversion Run;subst;split;[apply(ScanCursorQuotedNat.success_bounds _ _ _ _ Read)|reflexivity].
 - destruct(ScanFastString.scanString b i)as[value ending|tag error]eqn:Read;
   intro Run;inversion Run;subst;split;[apply(ScanFastString.success_bounds _ _ _ _ Read)|reflexivity].
Qed.
Local Opaque word byte U W quotedNatValue.
Theorem literal_word_endpoint m key start:LineLiteralKey key->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat start<wordModulus->
 literalWordEnd m key start=W(Z.of_nat(readerEnd(lineLiteralParse key(frontInput m)start))).
Proof.
 intros[Key|Key]Size Start;subst key;unfold literalWordEnd,lineLiteralParse;
 cbn[keyCode];rewrite mapped_endpoint.
 - change(eqb(W(Z.of_nat 35))(W 35))with true;cbn.
   rewrite quoted_nat_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - change(eqb(W(Z.of_nat 57))(W 35))with false;cbn.
   unfold sourceScanString;rewrite word_constant_value by lia;rewrite Nat2Z.id.
   destruct(ScanFastString.scanString(frontInput m)start);reflexivity.
Qed.
End AguaLFrontSourceLineLiteralReaders.
Print Assumptions AguaLFrontSourceLineLiteralReaders.literal_word_endpoint.
