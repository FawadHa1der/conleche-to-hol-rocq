(** Exact schema and required-mask dispatch for all sub_rec uses in line_rec.
    Unsupported top-level payload keys are intentionally excluded. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceRecord
 AguaLFrontSourceRecordEnds AguaLFrontSourceSubEnd ScanTypes ScanCursorAppExpr ScanCursorLamExpr
 ScanCursorForallExpr ScanCursorLetExpr ScanCursorConstExpr ScanCursorProjExpr ScanCursorStrName ScanCursorNumName.
Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceRecord AguaLFrontSourceSubEnd ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordSchemaDispatch.
Definition RecordKind key:Prop:=match key with
 |kApp|kLam|kForallE|kLetE|kConst|kProj|kStr|kNum=>True|_=>False end.
Definition recordMask key:nat:=match key with
 |kApp|kConst|kStr|kNum=>3|kLam|kForallE=>15|kLetE=>27|kProj=>7|_=>0 end.
Definition schemaEnd b key i:nat:=match key with
 |kApp=>readerEnd(ScanCursorAppExpr.scanAppExpr b i)
 |kLam=>readerEnd(ScanCursorLamExpr.scanLamExpr b i)
 |kForallE=>readerEnd(ScanCursorForallExpr.scanForallExpr b i)
 |kLetE=>readerEnd(ScanCursorLetExpr.scanLetExpr b i)
 |kConst=>readerEnd(ScanCursorConstExpr.scanConstExpr b i)
 |kProj=>readerEnd(ScanCursorProjExpr.scanProjExpr b i)
 |kStr=>readerEnd(ScanCursorStrName.scanStrName b i)
 |kNum=>readerEnd(ScanCursorNumName.scanNumName b i)
 |_=>0 end.
Lemma record_mask_bound key:(recordMask key<32)%nat.
Proof. destruct key;cbn[recordMask];lia. Qed.
Theorem schema_endpoint m key i:RecordKind key ->
 hd(W 0)(sourceRecord m key(recordMask key)i)=W(Z.of_nat(schemaEnd(frontInput m)key i)).
Proof.
 destruct key;cbn[RecordKind];intro Kind;try contradiction;cbn[recordMask schemaEnd].
 all:first[apply AguaLFrontSourceRecordEnds.application|apply AguaLFrontSourceRecordEnds.lambda|
 apply AguaLFrontSourceRecordEnds.forall_expression|apply AguaLFrontSourceRecordEnds.let_expression|
 apply AguaLFrontSourceRecordEnds.constant|apply AguaLFrontSourceRecordEnds.projection|
 apply AguaLFrontSourceRecordEnds.string_name|apply AguaLFrontSourceRecordEnds.numeric_name].
Qed.
End AguaLFrontSourceRecordSchemaDispatch.
Print Assumptions AguaLFrontSourceRecordSchemaDispatch.schema_endpoint.
