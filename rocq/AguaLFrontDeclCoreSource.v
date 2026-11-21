(** Ordinary declaration core interpretation at the direct typed source
    readers. Names, levels, types and values retain their original IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Scan ScanTypes ScanCursorResult ScanCursorObject
 ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl
 AguaLFrontDeclCoreFields AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontDeclCoreFields AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload.
Unset Implicit Arguments.
Module AguaLFrontDeclCoreSource.
Definition ordinaryReader kind:=match kind with
 |OrdinaryAxiom=>ScanCursorAxiomDecl.scanAxiomDecl|OrdinaryDefinition=>ScanCursorDefDecl.scanDefDecl
 |OrdinaryTheorem=>ScanCursorThmDecl.scanThmDecl|OrdinaryOpaque=>ScanCursorOpaqueDecl.scanOpaqueDecl
 |OrdinaryQuotient=>ScanCursorQuotDecl.scanQuotDecl end.
Definition ordinaryFinish kind:=match kind with
 |OrdinaryAxiom=>ScanCursorAxiomDecl.finish|OrdinaryDefinition=>ScanCursorDefDecl.finish
 |OrdinaryTheorem=>ScanCursorThmDecl.finish|OrdinaryOpaque=>ScanCursorOpaqueDecl.finish
 |OrdinaryQuotient=>ScanCursorQuotDecl.finish end.
Theorem ordinary_reader_generic kind b i:
 ordinaryReader kind b i=mapResult(ordinaryFinish kind)
  (scanObject(ordinaryFields kind)(ordinaryRequired kind)Scan.initialDecl b i).
Proof.
 destruct kind;cbn[ordinaryReader ordinaryFinish ordinaryFields ordinaryRequired];
 first[apply ScanCursorAxiomDecl.generic|apply ScanCursorDefDecl.generic|apply ScanCursorThmDecl.generic
 |apply ScanCursorOpaqueDecl.generic|apply ScanCursorQuotDecl.generic].
Qed.
Definition DeclarationCVPayload m values(cv:CVRec):Prop:=
 NaturalValue(nth 1 values(W 0))(cvName cv)/\
 ListPointer m(nth 2 values(W 0))(cvLevelParams cv)/\
 NaturalValue(nth 3 values(W 0))(cvType cv).
Definition DeclarationCorePayload m values record:=match record with
 |DRAx cv _|DRQuot cv _=>DeclarationCVPayload m values cv
 |DRDef cv value _ _|DRThm cv value|DROpaque cv value _=>
  DeclarationCVPayload m values cv/\NaturalValue(nth 4 values(W 0))value
 |_=>False end.
Lemma ordinary_finish_core kind m values source:
 NaturalValue(nth 1 values(W 0))(cvName(Scan.declCV source))->
 ListPointer m(nth 2 values(W 0))(cvLevelParams(Scan.declCV source))->
 NaturalValue(nth 3 values(W 0))(cvType(Scan.declCV source))->
 NaturalValue(nth 4 values(W 0))(Scan.declValue source)->
 DeclarationCorePayload m values(ordinaryFinish kind source).
Proof. destruct kind;intros;repeat split;assumption. Qed.
End AguaLFrontDeclCoreSource.
Print Assumptions AguaLFrontDeclCoreSource.ordinary_finish_core.
