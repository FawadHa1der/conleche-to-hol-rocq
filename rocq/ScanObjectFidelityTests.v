(** Concrete Fast rejection/validation order at the complete object interfaces. *)
From Stdlib Require Import Lists.List Strings.String micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorConstExprWord ScanCursorLamExprWord
 ScanCursorForallExprWord ScanCursorLetExprWord ScanCursorStrNameWord.
Import ListNotations ScanTypes ScanCursorResult.
Module ScanObjectFidelityTests.
Example binder_fields_validated:
 ScanCursorLamExprWord.scanLamExpr 512(bytes "{""binderInfo"":""default"",""body"":2,""name"":99,""type"":3}")0=Success(ERLam 3 2) 52.
Proof. rewrite ScanCursorLamExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example missing_dropped_name:
 ScanCursorLamExprWord.scanLamExpr 512(bytes "{""binderInfo"":""default"",""body"":2,""type"":3}")0=Failure missingKey 41.
Proof. rewrite ScanCursorLamExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example malformed_binder:
 ScanCursorForallExprWord.scanForallExpr 512(bytes "{""binderInfo"":""wat"",""body"":2,""name"":99,""type"":3}")0=Failure badBinderInfo 14.
Proof. rewrite ScanCursorForallExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example duplicate_before_value:
 ScanCursorLamExprWord.scanLamExpr 512(bytes "{""name"":0,""name"":x}")0=Failure duplicateKey 10.
Proof. rewrite ScanCursorLamExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example optional_nondep_omitted:
 ScanCursorLetExprWord.scanLetExpr 512(bytes "{""body"":1,""name"":0,""type"":2,""value"":3}")0=Success(ERLet 2 3 1) 38.
Proof. rewrite ScanCursorLetExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example present_nondep_validated:
 ScanCursorLetExprWord.scanLetExpr 512(bytes "{""body"":1,""name"":0,""type"":2,""value"":3,""nondep"":0}")0=Failure expectedBool 47.
Proof. rewrite ScanCursorLetExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example constant_list_trailing_comma:
 ScanCursorConstExprWord.scanConstExpr 512(bytes "{""name"":0,""us"":[1,]}")0=Failure expectedList 18.
Proof. rewrite ScanCursorConstExprWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example unpaired_surrogate_replacement:
 ScanCursorStrNameWord.scanStrName 512(bytes "{""pre"":0,""str"":""\uD800""}")0=Success(NRStr 0[239;191;189])24.
Proof. rewrite ScanCursorStrNameWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example malformed_hex_rejected:
 ScanCursorStrNameWord.scanStrName 512(bytes "{""pre"":0,""str"":""\uZZZZ""}")0=Failure badEscape 15.
Proof. rewrite ScanCursorStrNameWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
End ScanObjectFidelityTests.
