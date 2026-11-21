(** The actual direct ordinary reader fixes the typed record constructor,
    so the physical declaration tag cannot be detached from its payload. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Scan ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource.
Unset Implicit Arguments.
Module AguaLFrontDeclRecordKind.
Definition OrdinaryRecordKind kind record:Prop:=match kind,record with
 |OrdinaryAxiom,DRAx _ _|OrdinaryDefinition,DRDef _ _ _ _|OrdinaryTheorem,DRThm _ _
 |OrdinaryOpaque,DROpaque _ _ _|OrdinaryQuotient,DRQuot _ _=>True|_,_=>False end.
Theorem ordinary_reader_record_kind kind b i record ending:
 ordinaryReader kind b i=Success record ending->OrdinaryRecordKind kind record.
Proof.
 rewrite ordinary_reader_generic.
 destruct(scanObject(ordinaryFields kind)(ordinaryRequired kind)Scan.initialDecl b i)as[source endpoint|tag bad];
 cbn[mapResult];[|discriminate];intro Read;injection Read as Record End;subst record.
 destruct kind;exact I.
Qed.
End AguaLFrontDeclRecordKind.
Print Assumptions AguaLFrontDeclRecordKind.ordinary_reader_record_kind.
