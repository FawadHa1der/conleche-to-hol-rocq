(** A successful inductive scanner result has the actual three record families. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorIndDecl.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module AguaLFrontInductiveScanResult.
Theorem scan_inductive_result input start record ending:
 ScanCursorIndDecl.scanIndDecl input start=Success record ending->
 exists types ctors recs,record=DRInd types ctors recs.
Proof.
 rewrite ScanCursorIndDecl.generic.
 destruct(ScanCursorObject.scanObject ScanCursorIndDecl.fields 26([],[],[])input start)as[[[ctors recs]types]last|tag position];[|discriminate].
 cbn[ScanCursorObject.mapResult ScanCursorIndDecl.finish];intro Read;injection Read as Same End.
 exists types,ctors,recs;now subst record.
Qed.
End AguaLFrontInductiveScanResult.
Print Assumptions AguaLFrontInductiveScanResult.scan_inductive_result.
