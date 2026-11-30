#!/usr/bin/env python3
"""Compose the enclosing validator's real tail call and exact source result."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveNestedSource AguaCheckerSourceProgram
 AguaCheckerInductiveNested AguaCheckerFrontInductiveRecsGo AguaCheckerFrontInductiveRecs AguaLFrontInductiveTailCode AguaLRuntimeSelectedReturn.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveNestedSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLFrontInductiveTailCode AguaLRuntimeSelectedReturn.

From ConLeche Require Import AguaLFrontInductiveKInputs AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveCtorVector AguaLTemporaryLevelMemory AguaLTemporaryLevelInductiveVectors AguaCheckerFrontInductiveKRetained AguaCheckerFrontInductiveTailRecs.
Import AguaLFrontInductiveKInputs AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveCtorVector AguaLTemporaryLevelMemory AguaLTemporaryLevelInductiveVectors AguaCheckerFrontInductiveKRetained AguaCheckerFrontInductiveTailRecs.
From ConLeche Require Import AguaLFrontInductiveWorkCode AguaLWordStoreFrame AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderProtected AguaLFrontInductiveVectorOwnership AguaLFrontInductiveCtorLimits AguaLFrontInductiveMapSource AguaCheckerFrontInductiveOrder AguaCheckerFrontInductiveTailK.
Import AguaLFrontInductiveWorkCode AguaLWordStoreFrame AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderProtected AguaLFrontInductiveVectorOwnership AguaLFrontInductiveCtorLimits AguaLFrontInductiveMapSource AguaCheckerFrontInductiveOrder AguaCheckerFrontInductiveTailK.
From ConLeche Require Import AguaLStoreFuelCode AguaCheckerStoreFuel AguaCheckerFrontInductiveTailOrder.
Import AguaLStoreFuelCode.
From ConLeche Require Import AguaLFrontInductiveValidationCode AguaLFrontInductiveValidationSource AguaLFrontInductiveTypeCheckSource AguaCheckerFrontInductiveTail.
Import AguaLFrontInductiveValidationCode AguaLFrontInductiveValidationSource AguaLFrontInductiveTypeCheckSource AguaCheckerFrontInductiveTail.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_inductive_validation_tail names levels lists graph persistent scratch fuel s typeRecords ctorRecords recRecords
 typeNames types ctorNames listed handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)(locals s 0)typeRecords->CtorVector(heap s)(locals s 2)ctorRecords->RecVector(heap s)(locals s 4)recRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 NameVector(heap s)(locals s 7)typeNames->VectorOwned(heap s)(locals s 7)(List.length typeNames)->
 ExprVector levels(heap s)(locals s 8)types->VectorOwned(heap s)(locals s 8)(List.length types)->
 NameVector(heap s)(locals s 9)(List.concat listed)->VectorOwned(heap s)(locals s 9)(List.length(List.concat listed))->
 NameVector(heap s)(locals s 10)ctorNames->VectorOwned(heap s)(locals s 10)(List.length ctorNames)->
 existsb typeIsUnsafe typeRecords=false->forallb(Nat.eqb(firstTypeParams typeRecords))(map typeNumParams typeRecords)=true->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(typeCV record)))typeRecords=inr typeNames->
 ExportC.mapM(fun record=>ExportC.expr(ExportC.stateLk raw)(cvType(typeCV record)))typeRecords=inr types->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(ctorCV record)))ctorRecords=inr ctorNames->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name(ExportC.stateLk raw))(typeCtors record))typeRecords=inr listed->
 Syntax.Name_nodup(List.concat listed)=true->List.length(List.concat listed)=List.length ctorRecords->
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat(firstTypeParams typeRecords)<1000000000000000000->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length ctorRecords))->locals s 5=W(Z.of_nat(List.length recRecords))->locals s 6=W(Z.of_nat(firstTypeParams typeRecords))->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viValidateTail s=Ok(signal,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)(locals s 0)typeRecords/\CtorVector(heap final)(locals s 2)ctorRecords/\RecVector(heap final)(locals s 4)recRecords/\
 exists output ordered pointers,signal=Returned[output;W(Z.of_nat(firstTypeParams typeRecords))]/\
 ExportC.validateInd(ExportC.stateLk raw)typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords)/\
 Forall2(CtorPointer(locals s 2)ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords.
Proof.
 intros State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned Safe Agree NameSource TypeSource CtorSource ListedSource Nodup Count TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount Params Run.
 pose proof(source_map_length _ _ _ CtorSource)as CtorLength.
 assert(FlatCount:List.length(List.concat listed)=List.length ctorNames)by lia.
 assert(Args:evalArgs[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Var 10]s=
 Ok[locals s 0;W(Z.of_nat(List.length typeRecords));locals s 2;W(Z.of_nat(List.length ctorRecords));locals s 4;W(Z.of_nat(List.length recRecords));W(Z.of_nat(firstTypeParams typeRecords));locals s 7;locals s 8;locals s 9;locals s 10]).
 { cbn[evalArgs evalE bind];rewrite TypeCount,CtorCount,RecCount,Params;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[13%nat]"vi_tail"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Var 10]_ s
 [locals s 0;W(Z.of_nat(List.length typeRecords));locals s 2;W(Z.of_nat(List.length ctorRecords));locals s 4;W(Z.of_nat(List.length recRecords));W(Z.of_nat(firstTypeParams typeRecords));locals s 7;locals s 8;locals s 9;locals s 10]signal final Args Run)
 as[values[after[Call Tail]]].
 destruct(checker_inductive_tail names levels lists graph persistent scratch fuel s(locals s 0)typeRecords(locals s 2)ctorRecords(locals s 4)recRecords(firstTypeParams typeRecords)(locals s 7)(locals s 8)(locals s 9)(locals s 10)typeNames types ctorNames listed handles nameHandles levelHandles raw values after
 State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned NameSource TypeSource CtorSource ListedSource FlatCount TypeBound CtorBound RecBound ParamsBound Call)
 as(Locals & After & TypesAfter & CtorsAfter & RecsAfter & output & ordered & pointers & middle & Values & Protected & Frame & Ordered & Pointers & Prefix & Length & Checked);subst values.
 cbn[step evalArgs evalE bind setLocs setLoc heap locals Nat.eqb hd tl]in Tail;rewrite Locals,Params in Tail.
 injection Tail as Signal Final;subst signal final.
 split;[exact After|split;[exact TypesAfter|split;[exact CtorsAfter|split;[exact RecsAfter|]]]].
 exists output,ordered,pointers;split;[reflexivity|split].
 - exact(validation_source(ExportC.stateLk raw)typeRecords ctorRecords recRecords typeNames types listed ctorNames ordered Safe Agree NameSource TypeSource ListedSource CtorSource Nodup Count Ordered Checked).
 - split;[exact Pointers|split;assumption].
Qed.
Print Assumptions checker_inductive_validation_tail.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveValidationTail.v').write_text(TEXT)
 print('Generated real validator tail call to exact source validation result.')
if __name__=='__main__':main()
