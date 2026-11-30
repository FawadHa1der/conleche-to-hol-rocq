#!/usr/bin/env python3
"""Derive source duplicate and count checks from the actual validator guards."""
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
From ConLeche Require Import AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontInductiveValidationGuards AguaCheckerInductiveNodup AguaCheckerFrontInductiveValidationTail.
Import AguaLArenaNameLevelState AguaLFrontEightSourceState AguaLFrontInductiveValidationGuards.
Theorem checker_inductive_validation_nodup names levels lists graph persistent scratch fuel s typeRecords ctorRecords recRecords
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
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat(firstTypeParams typeRecords)<1000000000000000000->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length ctorRecords))->locals s 5=W(Z.of_nat(List.length recRecords))->locals s 6=W(Z.of_nat(firstTypeParams typeRecords))->
 locals s 11=W(Z.of_nat(List.length(List.concat listed)))->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viValidateNodup s=Ok(signal,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)(locals s 0)typeRecords/\CtorVector(heap final)(locals s 2)ctorRecords/\RecVector(heap final)(locals s 4)recRecords/\
 exists output ordered pointers,signal=Returned[output;W(Z.of_nat(firstTypeParams typeRecords))]/\
 ExportC.validateInd(ExportC.stateLk raw)typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords)/\
 Forall2(CtorPointer(locals s 2)ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords.
Proof.
 intros State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned Safe Agree NameSource TypeSource CtorSource ListedSource TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount Params FlatCount Run.
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts ExprIds LevelIds NameIds]Literals].
 assert(Args:evalArgs[Var 9;Var 11;Const(W 0)]s=Ok[locals s 9;W(Z.of_nat(List.length(List.concat listed)));W 0]).
 { cbn[evalArgs evalE bind];rewrite FlatCount;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[12%nat]"ifl_nodup"[Var 9;Var 11;Const(W 0)]_ s
 [locals s 9;W(Z.of_nat(List.length(List.concat listed)));W 0]signal final Args Run)as[values[after[Call Tail]]].
 destruct(checker_inductive_nodup_source fuel names s(locals s 9)(List.concat listed)values after(state_names _ _ _ Shared)Closed Flat(proj1 FlatOwned)Call)as[After Values];subst after values.
 destruct(validation_duplicate AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(setLocs s[12%nat][if Syntax.Name_nodup(List.concat listed)then W 1 else W 0])(List.concat listed)signal final eq_refl Tail)as[Nodup CountRun].
 destruct(validation_count AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(setLocs s[12%nat][if Syntax.Name_nodup(List.concat listed)then W 1 else W 0])(List.length(List.concat listed))(List.length ctorRecords)signal final FlatCount CtorCount(proj1 FlatOwned)CtorBound CountRun)as[Count TailRun].
 exact(checker_inductive_validation_tail names levels lists graph persistent scratch fuel(setLocs s[12%nat][if Syntax.Name_nodup(List.concat listed)then W 1 else W 0])typeRecords ctorRecords recRecords typeNames types ctorNames listed handles nameHandles levelHandles raw signal final
 State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned Safe Agree NameSource TypeSource CtorSource ListedSource Nodup Count TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount Params TailRun).
Qed.
Print Assumptions checker_inductive_validation_nodup.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveValidationNodup.v').write_text(TEXT)
 print('Generated actual validator duplicate/count checks with source result.')
if __name__=='__main__':main()
