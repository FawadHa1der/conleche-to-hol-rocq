(** The complete physical ordinary payload exposes precisely the source
    constant-value IDs and, where required, the source body expression ID. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import ScanTypes ExportC X64Words AguaLFrontSourcePayloadNatural
 AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource AguaLFrontDeclRichAssembly.
Import ListNotations ScanTypes X64Words AguaLFrontSourcePayloadNatural
 AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource AguaLFrontDeclRichAssembly.
Unset Implicit Arguments.
Module AguaLFrontDeclSourceParts.
Definition declarationCV record:=match record with
 |DRAx cv _|DRDef cv _ _ _|DRThm cv _|DROpaque cv _ _|DRQuot cv _=>Some cv|_=>None end.
Definition declarationBody record:=match record with
 |DRDef _ i _ _|DRThm _ i|DROpaque _ i _=>Some i|_=>None end.
Theorem declaration_source_parts m values record:
 DeclarationPayload m values record->exists cv,declarationCV record=Some cv/\
 DeclarationCVPayload m values cv/\forall i,declarationBody record=Some i->NaturalValue(nth 4 values(W 0))i.
Proof.
 intros[Core Meta];destruct record as[cv unsafe|cv v h safety|cv v|cv v unsafe|cv text|tys cts rcs];
 cbn[DeclarationCorePayload]in Core;try contradiction.
 all:exists cv;split;[reflexivity|].
 all:split;[first[exact Core|exact(proj1 Core)]|].
 all:intros i Body;cbn[declarationBody]in Body;try discriminate;
 injection Body as Same;subst i;exact(proj2 Core).
Qed.
Theorem declaration_cv_result L record cv decoded:
 declarationCV record=Some cv->ExportC.cvOf L cv=inr decoded->DeclarationCvResult L record decoded.
Proof. destruct record;cbn[declarationCV DeclarationCvResult];try discriminate;intros Same Read;injection Same as Same;subst;exact Read. Qed.
End AguaLFrontDeclSourceParts.
Print Assumptions AguaLFrontDeclSourceParts.declaration_source_parts.
