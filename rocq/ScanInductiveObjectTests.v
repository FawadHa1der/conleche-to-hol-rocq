(** Source record-mask and metadata regressions at full indexed interfaces. *)
From Stdlib Require Import Lists.List Strings.String micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorIndCtorWord ScanCursorIndTypeWord ScanCursorIndRecWord.
Import ListNotations ScanTypes ScanCursorResult.
Module ScanInductiveObjectTests.
Example redundant_metadata_absent:
 ScanCursorIndCtorWord.scanIndCtor 512(bytes "{""isUnsafe"":false,""levelParams"":[],""name"":1,""numFields"":2,""numParams"":0,""type"":3}")0=Success(mkIndCtorRec(mkCVRec 1[]3)false 2 0 None None) 81.
Proof. rewrite ScanCursorIndCtorWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example redundant_metadata_retained:
 ScanCursorIndCtorWord.scanIndCtor 512(bytes "{""cidx"":7,""induct"":8,""isUnsafe"":false,""levelParams"":[],""name"":1,""numFields"":2,""numParams"":0,""type"":3}")0=Success(mkIndCtorRec(mkCVRec 1[]3)false 2 0(Some 7)(Some 8)) 101.
Proof. rewrite ScanCursorIndCtorWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example optional_metadata_duplicate:
 ScanCursorIndCtorWord.scanIndCtor 512(bytes "{""cidx"":0,""cidx"":x}")0=Failure duplicateKey 10.
Proof. rewrite ScanCursorIndCtorWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example optional_all_validated:
 ScanCursorIndTypeWord.scanIndType 512(bytes "{""all"":[x]}")0=Failure expectedList 8.
Proof. rewrite ScanCursorIndTypeWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
Example required_k_retained:
 ScanCursorIndRecWord.scanIndRec 512(bytes "{""isUnsafe"":false,""k"":true,""levelParams"":[],""name"":1,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":0,""rules"":[],""type"":2}")0=Success(mkIndRecRec(mkCVRec 1[]2)false true 0 1 1 0[]) 131.
Proof. rewrite ScanCursorIndRecWord.located_refines by(vm_compute;lia);vm_compute;reflexivity. Qed.
End ScanInductiveObjectTests.
