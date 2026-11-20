(** Typed source constructors selected by the exact record field key. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLFrontSourceLineRecordReaders AguaLFrontSourceRecordSchemaDispatch
 AguaLFrontSourceNumericObject ScanTypes ScanCursorResult ScanCursorObject ScanCursorPayload
 ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorLetExpr ScanCursorConstExpr ScanCursorProjExpr ScanCursorStrName.
Import AguaLFrontSourceLineRecordReaders AguaLFrontSourceRecordSchemaDispatch ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module AguaLFrontSourceLineRecordShape.
Definition RecordShape key pl:Prop:=match key,pl with
 |kStr,LPName(NRStr _ _)|kNum,LPName(NRNum _ _)
 |kApp,LPExpr(ERApp _ _)|kLam,LPExpr(ERLam _ _)|kForallE,LPExpr(ERForall _ _)
 |kLetE,LPExpr(ERLet _ _ _)|kProj,LPExpr(ERProj _ _ _)|kConst,LPExpr(ERConst _ _)=>True
 |_,_=>False end.
Theorem line_record_shape b key i pl ending:RecordKind key->
 lineRecordParse key b i=Success pl ending->RecordShape key pl.
Proof.
 destruct key;cbn[RecordKind];intro Kind;try contradiction;unfold lineRecordParse;cbn[ScanCursorPayload.readers];intro Read.
 all:try rewrite ScanCursorAppExpr.generic in Read;try rewrite ScanCursorLamExpr.generic in Read;
 try rewrite ScanCursorForallExpr.generic in Read;try rewrite ScanCursorLetExpr.generic in Read;
 try rewrite ScanCursorConstExpr.generic in Read;try rewrite ScanCursorProjExpr.generic in Read;
 try rewrite ScanCursorStrName.generic in Read;try rewrite AguaLFrontSourceNumericObject.generic in Read.
 all:match type of Read with context[ScanCursorObject.scanObject ?fields ?required ?initial ?input ?start]=>
 destruct(ScanCursorObject.scanObject fields required initial input start)as[next endpoint|tag error]eqn:Object end;
 cbn[ScanCursorObject.mapResult]in Read;try discriminate;inversion Read;subst pl ending.
 all:try exact I.
 all:destruct next as[[x y]z];exact I.
Qed.
End AguaLFrontSourceLineRecordShape.
Print Assumptions AguaLFrontSourceLineRecordShape.line_record_shape.
