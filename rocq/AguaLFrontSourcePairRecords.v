(** Exact accepted payloads for lambda, forall and numeric-name records.
    Actual sentinel checks are explicit; all local schema contracts are proved. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceRecord
 AguaLFrontSourceRecordSchemas AguaLFrontSourcePairPayloads AguaLFrontSourcePairRecord
 AguaLFrontSourceNumericObject ScanTypes ScanCursorResult ScanCursorObject
 ScanCursorLamExpr ScanCursorForallExpr ScanCursorNumName.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceRecord
 AguaLFrontSourceRecordSchemas AguaLFrontSourcePairPayloads AguaLFrontSourcePairRecord
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePairRecords.
Theorem lambda m i endpoint first second spare0 spare1:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kLam 15 i=[endpoint;first;second;spare0;spare1] ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorLamExpr.scanLamExpr(frontInput m)i=
  Success(ERLam(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Size Record Nonzero First Second.
 destruct(pair_record ScanCursorLamExpr.fields m kLam 15 i endpoint first second spare0 spare1
  (AguaLFrontSourceRecordSchemas.lambda m)(binder_payloads m Size)Record Nonzero First Second)
  as[ending[Read End]].
 exists ending;split;[rewrite ScanCursorLamExpr.generic,Read;reflexivity|exact End].
Qed.
Theorem forall_expression m i endpoint first second spare0 spare1:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kForallE 15 i=[endpoint;first;second;spare0;spare1] ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorForallExpr.scanForallExpr(frontInput m)i=
  Success(ERForall(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Size Record Nonzero First Second.
 destruct(pair_record ScanCursorForallExpr.fields m kForallE 15 i endpoint first second spare0 spare1
  (AguaLFrontSourceRecordSchemas.forall_expression m)(forall_payloads m Size)Record Nonzero First Second)
  as[ending[Read End]].
 exists ending;split;[rewrite ScanCursorForallExpr.generic,Read;reflexivity|exact End].
Qed.
Theorem numeric_name m i endpoint first second spare0 spare1:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
 sourceRecord m kNum 3 i=[endpoint;first;second;spare0;spare1] ->
 endpoint<>W 0 ->first<>W 18446744073709551615 ->second<>W 18446744073709551615 ->
 exists ending,ScanCursorNumName.scanNumName(frontInput m)i=
  Success(NRNum(Z.to_nat(U first))(Z.to_nat(U second)))ending /\ endpoint=W(Z.of_nat ending).
Proof.
 intros Size Record Nonzero First Second.
 destruct(pair_record numFields m kNum 3 i endpoint first second spare0 spare1
  (AguaLFrontSourceRecordSchemas.numeric_name m)(numeric_name_payloads m Size)Record Nonzero First Second)
  as[ending[Read End]].
 exists ending;split;[rewrite AguaLFrontSourceNumericObject.generic,Read;reflexivity|exact End].
Qed.
End AguaLFrontSourcePairRecords.
Print Assumptions AguaLFrontSourcePairRecords.lambda.
Print Assumptions AguaLFrontSourcePairRecords.numeric_name.
