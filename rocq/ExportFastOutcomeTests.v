(** Regressions for EOF positions, chunk-local auxiliary suffixes and the
    source's earlier-error precedence over a later cumulative size failure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes ExportC ExportLocated ExportFastDriver ExportFailureObservation.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportFastOutcomeTests.
Example eof_column:ExportFastDriver.parseBytesAt 256[123]=
 inl(ExportLocated.Located 1(Some 1)(ExportC.ScanFailure expectedComma[])).
Proof. vm_compute;reflexivity. Qed.
Example final_line_after_blank:ExportFastDriver.parseChunksAt 256[[10];[];[123]]=
 inl(ExportLocated.Located 2(Some 1)(ExportC.ScanFailure expectedComma[])).
Proof. vm_compute;reflexivity. Qed.
Example error_before_later_size:ExportFastDriver.parseChunksAt 8[[120;10];[32;32;32;32;32;32]]=
 inl(ExportLocated.Located 1(Some 0)(ExportC.ScanFailure expectedObject[120;10])).
Proof. vm_compute;reflexivity. Qed.
Example same_bytes_whole_guard:ExportFastDriver.parseBytesAt 8[120;10;32;32;32;32;32;32]=
 inl ExportLocated.SizeFailure.
Proof. vm_compute;reflexivity. Qed.
Example chunk_error_suffix:ExportFastDriver.parseChunksAt 256[[120;10];[32;32]]=
 inl(ExportLocated.Located 1(Some 0)(ExportC.ScanFailure expectedObject[120;10])).
Proof. vm_compute;reflexivity. Qed.
Example whole_error_suffix:ExportFastDriver.parseBytesAt 256[120;10;32;32]=
 inl(ExportLocated.Located 1(Some 0)(ExportC.ScanFailure expectedObject[120;10;32;32])).
Proof. vm_compute;reflexivity. Qed.
Example equal_observations:
 ExportFailureObservation.result(ExportFastDriver.parseChunksAt 256[[120;10];[32;32]])=
 ExportFailureObservation.result(ExportFastDriver.parseBytesAt 256[120;10;32;32]).
Proof. vm_compute;reflexivity. Qed.
End ExportFastOutcomeTests.
