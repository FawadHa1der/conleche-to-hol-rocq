(** Interleaved complete non-declaration lines and the five ordinary
    declaration forms. Inductive blocks remain a separate integration stage. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes ExportC AguaLFrontFileRecord AguaLFrontFileParse AguaLFrontSourceDeclLineReader.
Import ListNotations ScanTypes AguaLFrontFileRecord AguaLFrontFileParse AguaLFrontSourceDeclLineReader.
Unset Implicit Arguments.
Module AguaLFrontOrdinaryFileRecord.
Inductive ordinaryFileRecord:=OrdinaryFilePlain(record:fileRecord)|OrdinaryFileDecl(record:DeclRec).
Definition ordinaryFileScanLine record:=match record with
 |OrdinaryFilePlain r=>fileScanLine r|OrdinaryFileDecl r=>LRDecl r end.
Definition ordinaryFileAllowed record:=match record with
 |OrdinaryFilePlain _=>True|OrdinaryFileDecl r=>OrdinaryDeclaration r end.
Definition ordinaryFileRecordOf line:=match line with
 |LRDecl(DRInd _ _ _)=>None|LRDecl r=>Some(OrdinaryFileDecl r)
 |_=>option_map OrdinaryFilePlain(fileRecordOf line)end.
Theorem ordinary_file_record_of line record:ordinaryFileRecordOf line=Some record->
 ordinaryFileScanLine record=line/\ordinaryFileAllowed record.
Proof.
 destruct line as[i n|i u|i e|declaration| |];cbn[ordinaryFileRecordOf].
 all:try(destruct(fileRecordOf _)as[plain|]eqn:Plain;[|discriminate];intro Read;injection Read as Same;subst record;
 split;[cbn[ordinaryFileScanLine];apply file_record_of;exact Plain|exact I]).
 destruct declaration;cbn;try discriminate.
 all:intro Read;injection Read as Same;subst record;split;[reflexivity|exact I].
Qed.
Fixpoint applyOrdinaryFileLines st records:ExportC.Result StateD:=match records with
 |[]=>inr st|record::rest=>match ExportC.applyLine st(ordinaryFileScanLine record)with
 |inl error=>inl error|inr next=>applyOrdinaryFileLines next rest end end.
End AguaLFrontOrdinaryFileRecord.
Print Assumptions AguaLFrontOrdinaryFileRecord.ordinary_file_record_of.
