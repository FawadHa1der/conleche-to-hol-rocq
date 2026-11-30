(** Every source line form, including arbitrary inductive blocks, retains
    its exact source constructor and declaration append order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes ExportC AguaLFrontFileRecord AguaLFrontFileParse AguaLFrontSourceDeclLineReader.
Import ListNotations ScanTypes AguaLFrontFileRecord AguaLFrontFileParse AguaLFrontSourceDeclLineReader.
Unset Implicit Arguments.
Module AguaLFrontAllFileRecord.
Inductive allFileRecord:=AllFilePlain(record:fileRecord)|AllFileDecl(record:DeclRec).
Definition allFileScanLine record:=match record with
 |AllFilePlain r=>fileScanLine r|AllFileDecl r=>LRDecl r end.
Definition allFileRecordOf line:=match line with
 |LRDecl r=>Some(AllFileDecl r)
 |_=>option_map AllFilePlain(fileRecordOf line)end.
Theorem all_file_record_of line record:allFileRecordOf line=Some record->
 allFileScanLine record=line.
Proof.
 destruct line as[i n|i u|i e|declaration| |];cbn[allFileRecordOf].
 all:try(destruct(fileRecordOf _)as[plain|]eqn:Plain;[|discriminate];intro Read;injection Read as Same;subst record;
 cbn[allFileScanLine];apply file_record_of;exact Plain).
 intro Read;injection Read as Same;subst record;reflexivity.
Qed.
Fixpoint applyAllFileLines st records:ExportC.Result StateD:=match records with
 |[]=>inr st|record::rest=>match ExportC.applyLine st(allFileScanLine record)with
 |inl error=>inl error|inr next=>applyAllFileLines next rest end end.
End AguaLFrontAllFileRecord.
Print Assumptions AguaLFrontAllFileRecord.all_file_record_of.
