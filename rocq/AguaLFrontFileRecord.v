(** Complete line layout for the current non-declaration source fragment:
    mixed records and blank lines, including a final whitespace-only line. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes AguaLFrontMixedRecord.
Import ListNotations AguaLFrontMixedRecord.
Unset Implicit Arguments.
Module AguaLFrontFileRecord.
Inductive fileRecord:=FileMixed(record:mixedRecord)|FileBlank.
Definition fileScanLine record:=match record with
|FileMixed r=>mixedScanLine r|FileBlank=>ScanTypes.LRBlank end.
Definition fileFrontendLine record:=match record with
|FileMixed r=>mixedFrontendLine r|FileBlank=>Frontend.LRBlank end.
Fixpoint applyFileLines st records:=match records with
|[]=>inr st
|record::rest=>match applyLine st(fileFrontendLine record)with
 |inl e=>inl e|inr next=>applyFileLines next rest end end.
End AguaLFrontFileRecord.
