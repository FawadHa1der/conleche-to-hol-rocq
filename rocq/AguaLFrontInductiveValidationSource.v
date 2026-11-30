(** Successful literal validator phases compose to the exact source
    validateInd result, retaining the original nested-recursion bypass. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax ScanTypes Frontend ExportC AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveNestedSource.
Import ListNotations ScanTypes AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveNestedSource.
Unset Implicit Arguments.
Module AguaLFrontInductiveValidationSource.
Lemma first_type_parameters records:firstTypeParams records=hd 0(map typeNumParams records).
Proof. destruct records;reflexivity. Qed.
Theorem validation_source lookup typeRecords ctorRecords recRecords typeNames types listed ctorNames ordered:
 existsb typeIsUnsafe typeRecords=false->
 forallb(Nat.eqb(firstTypeParams typeRecords))(map typeNumParams typeRecords)=true->
 ExportC.mapM(fun record=>ExportC.name lookup(cvName(typeCV record)))typeRecords=inr typeNames->
 ExportC.mapM(fun record=>ExportC.expr lookup(cvType(typeCV record)))typeRecords=inr types->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name lookup)(typeCtors record))typeRecords=inr listed->
 ExportC.mapM(fun record=>ExportC.name lookup(cvName(ctorCV record)))ctorRecords=inr ctorNames->
 Syntax.Name_nodup(List.concat listed)=true->List.length(List.concat listed)=List.length ctorRecords->
 ExportC.orderCtors lookup(firstTypeParams typeRecords)ctorNames ctorRecords typeNames listed=inr ordered->
 ExportC.mapM(ExportC.validateRec lookup(firstTypeParams typeRecords)(List.length typeRecords)(List.length ordered)(ExportC.kExpected types listed ordered)typeNames types)
 (if existsb nestedType typeRecords then []else recRecords)=inr(repeat tt(List.length(if existsb nestedType typeRecords then []else recRecords)))->
 ExportC.validateInd lookup typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords).
Proof.
 intros Safe Params Names Types Listed Ctors Nodup Count Ordered Recs.
 unfold ExportC.validateInd;rewrite Safe,<-first_type_parameters,Params;cbn[negb ExportC.bind].
 rewrite Names;cbn[ExportC.bind];rewrite Types;cbn[ExportC.bind];rewrite Listed;cbn[ExportC.bind];rewrite Ctors;cbn[ExportC.bind].
 rewrite Nodup;cbn[negb];rewrite Count,Nat.eqb_refl;cbn[negb];rewrite Ordered;cbn[ExportC.bind].
 unfold nestedType in Recs;rewrite Recs;reflexivity.
Qed.
End AguaLFrontInductiveValidationSource.
Print Assumptions AguaLFrontInductiveValidationSource.validation_source.
