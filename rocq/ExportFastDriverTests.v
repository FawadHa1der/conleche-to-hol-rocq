(** Concrete source driver regressions: incomplete failures are carried, empty
    chunks continue, guards precede work, and nonzero cursors retain line offsets. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Frontend ScanTypes ExportC ExportLocated ExportFastDriver.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportFastDriverTests.
Definition error_location{A}(r:ExportLocated.Result A):option(nat*option nat*option ErrTag):=
 match r with inr _=>None|inl ExportLocated.SizeFailure=>Some(0,None,None)
 |inl(ExportLocated.Located n col reason)=>Some(n,col,match reason with ExportC.ScanFailure tag _=>Some tag|_=>None end)end.
Example incomplete_failure_is_carried:
 ExportFastDriver.feedChunk 256 StateD_init(bytes "{")0 9=inr(StateD_init,9,0).
Proof. vm_compute;reflexivity. Qed.
Example incomplete_success_is_carried:
 ExportFastDriver.feedChunk 256 StateD_init(bytes "{""ie"":7,""bvar"":0}")0 9=inr(StateD_init,9,0).
Proof. vm_compute;reflexivity. Qed.
Example empty_chunk_does_not_end_stream:
 ExportFastDriver.parseChunksAt 256[[];bytes "{""ie"":";[];bytes "7,""bvar"":0}";[10];[]]=
 ExportFastDriver.applyRecord StateD_init 1(LRExpr 7(ERBvar 0)).
Proof. vm_compute;reflexivity. Qed.
Example final_line_without_newline:
 ExportFastDriver.parseChunksAt 256[bytes "{""ie"":7,""bvar"":0}"]=
 ExportFastDriver.applyRecord StateD_init 1(LRExpr 7(ERBvar 0)).
Proof. vm_compute;reflexivity. Qed.
Example split_crlf:
 ExportFastDriver.parseChunksAt 256[bytes "{""ie"":7,""bvar"":0}"++[13];[10]]=
 ExportFastDriver.applyRecord StateD_init 1(LRExpr 7(ERBvar 0)).
Proof. vm_compute;reflexivity. Qed.
Example split_utf8_scalar:
 ExportFastDriver.parseChunksAt 256[bytes "{""ie"":7,""strVal"":"""++[195];[169]++bytes """}";[10]]=
 ExportFastDriver.applyRecord StateD_init 1(LRExpr 7(ERStrVal[195;169])).
Proof. vm_compute;reflexivity. Qed.
Example malformed_line_waits_for_newline:
 error_location(ExportFastDriver.parseChunksAt 256[bytes "{";[];[10]])=
 Some(1,Some 1,Some expectedComma).
Proof. vm_compute;reflexivity. Qed.
Example final_malformed_tail_is_checked:
 error_location(ExportFastDriver.parseChunksAt 256[bytes "{"])=Some(1,Some 1,Some expectedComma).
Proof. vm_compute;reflexivity. Qed.
Example size_guard_is_inclusive:
 ExportFastDriver.chunkStep 4 StateD_init[]0 2[10;10]=inl ExportLocated.SizeFailure.
Proof. vm_compute;reflexivity. Qed.
Example size_guard_precedes_scan:
 ExportFastDriver.chunkStep 1 StateD_init[]0 0[255]=inl ExportLocated.SizeFailure.
Proof. vm_compute;reflexivity. Qed.
Example later_line_relative_error:
 error_location(ExportFastDriver.parseChunksAt 256[[10];bytes "{";[10]])=
 Some(2,Some 1,Some expectedComma).
Proof. vm_compute;reflexivity. Qed.
Example nonzero_cursor_error:
 error_location(ExportFastDriver.finishChunk 256([0;0]++bytes "{"++[10])
   (ExportFastDriver.feedChunk 256 StateD_init([0;0]++bytes "{"++[10])2 8))=
 Some(9,Some 1,Some expectedComma).
Proof. vm_compute;reflexivity. Qed.
End ExportFastDriverTests.
