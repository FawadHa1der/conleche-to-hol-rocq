(** Actual sub_rec endpoints for every name/expression line payload equal
    their concrete typed source parser, including rejection. Successful
    typed records have the expected payload kind and physical cursor bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceRecordEntry AguaLFrontSourceRecord AguaLFrontSourceRecordSchemaDispatch
 AguaLFrontSourceLineState AguaLFrontSourceNumericObject AguaLFrontSourceContainerBounds AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject ScanCursorPayload
 ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorLetExpr ScanCursorConstExpr ScanCursorProjExpr
 ScanCursorStrName ScanCursorNumName.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceRecordEntry AguaLFrontSourceRecord AguaLFrontSourceRecordSchemaDispatch
 AguaLFrontSourceLineState AguaLFrontSourceNumericObject AguaLFrontSourceContainerBounds AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineRecordReaders.
Definition lineRecordParse key b i:=match ScanCursorPayload.readers key with
 |Some parse=>parse b i|None=>Failure unknownKey i end.
Definition lineRecordKind key:=match key with kStr|kNum=>1%nat|_=>3%nat end.
Lemma line_record_endpoint b key i:RecordKind key->readerEnd(lineRecordParse key b i)=schemaEnd b key i.
Proof.
 destruct key;cbn[RecordKind];intro Kind;try contradiction;
 unfold lineRecordParse;cbn[ScanCursorPayload.readers schemaEnd];apply mapped_endpoint.
Qed.
Theorem line_record_bounds b key i payload endpoint:RecordKind key->
 lineRecordParse key b i=Success payload endpoint->
 (i<endpoint<=List.length b)%nat/\linePayloadKind payload=lineRecordKind key.
Proof.
 destruct key;cbn[RecordKind];intro Kind;try contradiction;unfold lineRecordParse;cbn[ScanCursorPayload.readers];intro Read.
 all:try rewrite ScanCursorAppExpr.generic in Read;try rewrite ScanCursorLamExpr.generic in Read;
 try rewrite ScanCursorForallExpr.generic in Read;try rewrite ScanCursorLetExpr.generic in Read;
 try rewrite ScanCursorConstExpr.generic in Read;try rewrite ScanCursorProjExpr.generic in Read;
 try rewrite ScanCursorStrName.generic in Read;try rewrite AguaLFrontSourceNumericObject.generic in Read.
 all:match type of Read with context[ScanCursorObject.scanObject ?fields ?required ?initial ?input ?start]=>
 destruct(ScanCursorObject.scanObject fields required initial input start)as[next ending|tag error]eqn:Object end;
 cbn[ScanCursorObject.mapResult]in Read;try discriminate;inversion Read;subst payload endpoint;
 split;[eapply object_success_bounds;exact Object|reflexivity].
Qed.
Local Opaque word byte U W recordValue.
Theorem line_record_value_endpoint m key i:RecordKind key->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat i<wordModulus->
 hd(W 0)(recordValue m(W(Z.of_nat i))(W(Z.of_nat(keyCode key)))(W(Z.of_nat(recordMask key))))=
 W(Z.of_nat(readerEnd(lineRecordParse key(frontInput m)i))).
Proof.
 intros Kind Size Index;rewrite record_value_source by(first[exact Size|apply record_mask_bound]).
 rewrite word_constant_value by lia;rewrite Nat2Z.id,schema_endpoint by exact Kind.
 rewrite line_record_endpoint by exact Kind;reflexivity.
Qed.
End AguaLFrontSourceLineRecordReaders.
Print Assumptions AguaLFrontSourceLineRecordReaders.line_record_value_endpoint.
Print Assumptions AguaLFrontSourceLineRecordReaders.line_record_bounds.
