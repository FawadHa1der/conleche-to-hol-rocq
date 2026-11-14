(** Complete direct indexed line parser regressions: source branch order,
    optional metadata, concrete UTF8, exact located errors and tail sentinel. *)
From Stdlib Require Import Lists.List Strings.String micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLine.
Import ListNotations ScanTypes ScanCursorResult.
Module ScanFastLineTests.
Example complete_expression:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":7,""bvar"":0}"++[10])%list 0=Success(LRExpr 7(ERBvar 0)) 18.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example complete_without_newline_is_tail:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":7,""bvar"":0}") 0=Success(LRExpr 7(ERBvar 0)) 0.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example mixed_index_kind:
 ScanFastLine.scanLineFwd 512 (bytes "{""in"":7,""bvar"":0}"++[10])%list 0=Failure mixedKeys 16.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example duplicate_payload_before_value:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":7,""bvar"":0,""sort"":false}"++[10])%list 0=Failure duplicateKey 17.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example unknown_payload:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":7,""z"":0}"++[10])%list 0=Failure unknownKey 8.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example definition_optional_hints:
 ScanFastLine.scanLineFwd 512 (bytes "{""def"":{""levelParams"":[],""name"":1,""safety"":""safe"",""type"":2,""value"":3}}"++[10])%list 0=Success(LRDecl(DRDef(mkCVRec 1[]2)3(HRRegular 0)(bytes "safe"))) 71.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example hints_error_quote:
 ScanFastLine.scanLineFwd 512 (bytes "{""def"":{""hints"":{""x"":0}}}"++[10])%list 0=Failure badHints 17.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example metadata_nested_strings:
 ScanFastLine.scanLineFwd 512 (bytes "{""meta"":{""str"":""}"",""xs"":[1,{""x"":2}]}}"++[10])%list 0=Success LRHeader 38.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example metadata_newline_rejected:
 ScanFastLine.scanLineFwd 512 ([123;34;109;101;116;97;34;58;123;10;125;125]++[10])%list 0=Failure expectedObject 8.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example raw_string_field:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":1,""strVal"":""x""}"++[10])%list 0=Success(LRExpr 1(ERStrVal(bytes "x"))) 22.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example surrogate_string_replacement:
 ScanFastLine.scanLineFwd 512 (bytes "{""in"":1,""str"":{""pre"":0,""str"":""\uD800""}}"++[10])%list 0=Success(LRName 1(NRStr 0[239;191;189])) 40.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example plain_leading_zero_rejected:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":0000000000000000001,""bvar"":0}"++[10])%list 0=Failure expectedNat 6.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example quoted_long_decimal_fallback:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":1,""natVal"":""0000000000000000001""}"++[10])%list 0=Success(LRExpr 1(ERNatVal 1)) 40.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example trailing_garbage:
 ScanFastLine.scanLineFwd 512 (bytes "{""ie"":7,""bvar"":0}x"++[10])%list 0=Failure trailing 17.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example blank_newline:ScanFastLine.scanLineFwd 512[32;9;10]0=Success LRBlank 3.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
Example blank_tail:ScanFastLine.scanLineFwd 512[32;9]0=Success LRBlank 0.
Proof. rewrite ScanFastLine.natural_refines by(vm_compute;repeat constructor;lia);vm_compute;reflexivity. Qed.
End ScanFastLineTests.
