(** The source-only forward scanner reconstructs every exact pinned prelude
    record. This evidence contains no assumed successful runtime calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePreludeBytes AguaLFrontAllFileRecord AguaLFrontAllFileInput AguaLFrontAllFileSuffix AguaLFrontAllFileChunks.
Import ListNotations AguaLFrontAllFileRecord AguaLFrontAllFileInput AguaLFrontAllFileSuffix AguaLFrontAllFileChunks.
Unset Implicit Arguments.
Module AguaLFrontPreludeRecords.
Definition preludeRecords:list allFileRecord:=Eval vm_compute in
 match scanAllFileChunks SourcePreludeBytes.chunks with Some records=>records|None=>[]end.
Theorem prelude_records_scanned:
 scanAllFileChunks SourcePreludeBytes.chunks=Some preludeRecords.
Proof. vm_compute;reflexivity. Qed.
Local Opaque SourcePreludeBytes.bytes preludeRecords.
Theorem prelude_records_input:AllFileInputLines SourcePreludeBytes.bytes 0 preludeRecords.
Proof. exact(chunks_input SourcePreludeBytes.chunks preludeRecords prelude_records_scanned). Qed.
End AguaLFrontPreludeRecords.
Print Assumptions AguaLFrontPreludeRecords.prelude_records_input.
