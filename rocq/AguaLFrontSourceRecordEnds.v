(** All eight single-pass sub-object endpoints equal the actual Fast source
    record readers. No schema/reader agreement remains as a hypothesis.
    This theorem deliberately does not identify their numeric payloads. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceRecord
 AguaLFrontSourceRecordEntryEndpoint AguaLFrontSourceRecordSchemas AguaLFrontSourceNumericObject
 AguaLFrontSourceSubEnd ScanTypes ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr
 ScanCursorLetExpr ScanCursorConstExpr ScanCursorProjExpr ScanCursorStrName ScanCursorNumName.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceRecord
 AguaLFrontSourceRecordEntryEndpoint AguaLFrontSourceRecordSchemas AguaLFrontSourceSubEnd ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordEnds.
Theorem application m i:hd(W 0)(sourceRecord m kApp 3 i)=
 W(Z.of_nat(readerEnd(ScanCursorAppExpr.scanAppExpr(frontInput m)i))).
Proof. rewrite ScanCursorAppExpr.generic,map_endpoint;apply source_record_entry_endpoint;apply application. Qed.
Theorem lambda m i:hd(W 0)(sourceRecord m kLam 15 i)=
 W(Z.of_nat(readerEnd(ScanCursorLamExpr.scanLamExpr(frontInput m)i))).
Proof. rewrite ScanCursorLamExpr.generic,map_endpoint;apply source_record_entry_endpoint;apply lambda. Qed.
Theorem forall_expression m i:hd(W 0)(sourceRecord m kForallE 15 i)=
 W(Z.of_nat(readerEnd(ScanCursorForallExpr.scanForallExpr(frontInput m)i))).
Proof. rewrite ScanCursorForallExpr.generic,map_endpoint;apply source_record_entry_endpoint;apply forall_expression. Qed.
Theorem let_expression m i:hd(W 0)(sourceRecord m kLetE 27 i)=
 W(Z.of_nat(readerEnd(ScanCursorLetExpr.scanLetExpr(frontInput m)i))).
Proof. rewrite ScanCursorLetExpr.generic,map_endpoint;apply source_record_entry_endpoint;apply let_expression. Qed.
Theorem constant m i:hd(W 0)(sourceRecord m kConst 3 i)=
 W(Z.of_nat(readerEnd(ScanCursorConstExpr.scanConstExpr(frontInput m)i))).
Proof. rewrite ScanCursorConstExpr.generic,map_endpoint;apply source_record_entry_endpoint;apply constant. Qed.
Theorem projection m i:hd(W 0)(sourceRecord m kProj 7 i)=
 W(Z.of_nat(readerEnd(ScanCursorProjExpr.scanProjExpr(frontInput m)i))).
Proof. rewrite ScanCursorProjExpr.generic,map_endpoint;apply source_record_entry_endpoint;apply projection. Qed.
Theorem string_name m i:hd(W 0)(sourceRecord m kStr 3 i)=
 W(Z.of_nat(readerEnd(ScanCursorStrName.scanStrName(frontInput m)i))).
Proof. rewrite ScanCursorStrName.generic,map_endpoint;apply source_record_entry_endpoint;apply string_name. Qed.
Theorem numeric_name m i:hd(W 0)(sourceRecord m kNum 3 i)=
 W(Z.of_nat(readerEnd(ScanCursorNumName.scanNumName(frontInput m)i))).
Proof. rewrite AguaLFrontSourceNumericObject.generic,map_endpoint;apply source_record_entry_endpoint;apply numeric_name. Qed.
End AguaLFrontSourceRecordEnds.
Print Assumptions AguaLFrontSourceRecordEnds.application.
Print Assumptions AguaLFrontSourceRecordEnds.numeric_name.
