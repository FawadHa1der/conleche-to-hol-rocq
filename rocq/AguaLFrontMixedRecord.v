(** Mixed original source records: both names, all universes, all ten
    expressions, and the header. Declarations and blank lines are separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes AguaLFrontSourceNameLevelLines AguaLFrontTenSourceRecord.
Import ListNotations ScanTypes AguaLFrontSourceNameLevelLines AguaLFrontTenSourceRecord.
Unset Implicit Arguments.
Module AguaLFrontMixedRecord.
Inductive mixedRecord:=
| MixedName(i:nat)(record:NameRec)
| MixedLevel(i:nat)(record:LevelRec)
| MixedExpr(i:nat)(record:tenExprRecord)
| MixedHeader.
Definition mixedScanLine record:=match record with
|MixedName i r=>ScanTypes.LRName i r
|MixedLevel i r=>ScanTypes.LRLevel i r
|MixedExpr i r=>ScanTypes.LRExpr i(tenScanRecord r)
|MixedHeader=>ScanTypes.LRHeader end.
Definition mixedFrontendLine record:=match record with
|MixedName i r=>sourceNameLine i r
|MixedLevel i r=>sourceLevelLine i r
|MixedExpr i r=>tenFrontendLine i r
|MixedHeader=>Frontend.LRHeader end.
Lemma mixed_scan_nonblank record:mixedScanLine record<>ScanTypes.LRBlank.
Proof. destruct record;discriminate. Qed.
Fixpoint applyMixedLines st records:=match records with
|[]=>inr st
|record::rest=>match applyLine st(mixedFrontendLine record)with
 |inl e=>inl e|inr next=>applyMixedLines next rest end end.
End AguaLFrontMixedRecord.
Print Assumptions AguaLFrontMixedRecord.mixed_scan_nonblank.
