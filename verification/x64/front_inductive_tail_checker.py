#!/usr/bin/env python3
"""Bind the original whole validator tail to its exact ordered source checks."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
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
From ConLeche Require Import AguaLStoreFuelCode AguaCheckerStoreFuel AguaCheckerFrontInductiveTailOrder @PARTS@.
Import AguaLStoreFuelCode.
Theorem checker_inductive_tail_definition:AguaCheckerSourceFn@TAIL@=exactViTail.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_tail_lookup:lookup AguaCheckerSourceProgram "vi_tail"=Some exactViTail.
Proof. rewrite <-checker_inductive_tail_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke storeFuel.
Theorem checker_inductive_tail names levels lists graph persistent scratch fuel s typeBase typeRecords ctorBase ctorRecords recBase recRecords params ownerBase exprBase flatBase ctorNamesBase
 typeNames types ctorNames listed handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)typeBase typeRecords->CtorVector(heap s)ctorBase ctorRecords->RecVector(heap s)recBase recRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 NameVector(heap s)ownerBase typeNames->VectorOwned(heap s)ownerBase(List.length typeNames)->
 ExprVector levels(heap s)exprBase types->VectorOwned(heap s)exprBase(List.length types)->
 NameVector(heap s)flatBase(List.concat listed)->VectorOwned(heap s)flatBase(List.length(List.concat listed))->
 NameVector(heap s)ctorNamesBase ctorNames->VectorOwned(heap s)ctorNamesBase(List.length ctorNames)->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(typeCV record)))typeRecords=inr typeNames->
 ExportC.mapM(fun record=>ExportC.expr(ExportC.stateLk raw)(cvType(typeCV record)))typeRecords=inr types->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(ctorCV record)))ctorRecords=inr ctorNames->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name(ExportC.stateLk raw))(typeCtors record))typeRecords=inr listed->
 List.length(List.concat listed)=List.length ctorNames->Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_tail"[typeBase;W(Z.of_nat(List.length typeRecords));ctorBase;W(Z.of_nat(List.length ctorRecords));recBase;W(Z.of_nat(List.length recRecords));W(Z.of_nat params);ownerBase;exprBase;flatBase;ctorNamesBase]s=Ok(returned,final)->
 locals final=locals s/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)typeBase typeRecords/\CtorVector(heap final)ctorBase ctorRecords/\RecVector(heap final)recBase recRecords/\
 exists output ordered pointers middle,returned=[output]/\OrderProtected(heap s)middle output(List.length ctorRecords)/\TemporaryLevelFrame middle(heap final)/\
 ExportC.orderCtors(ExportC.stateLk raw)params ctorNames ctorRecords typeNames listed=inr ordered/\
 Forall2(CtorPointer ctorBase ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords/\
 let selected:=if existsb nestedType typeRecords then []else recRecords in
 ExportC.mapM(ExportC.validateRec(ExportC.stateLk raw)params(List.length typeRecords)(List.length ordered)(ExportC.kExpected types listed ordered)typeNames types)selected=inr(repeat tt(List.length selected)).
Proof.
 intros State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned NameSource TypeSource CtorSource ListedSource FlatCount TypeBound CtorBound RecBound ParamsBound Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViTail)in Run;[|exact checker_inductive_tail_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactViTail)with viTailBody in Body.
 set(initial:=AguaL.State(heap s)(localsInit[typeBase;W(Z.of_nat(List.length typeRecords));ctorBase;W(Z.of_nat(List.length ctorRecords));recBase;W(Z.of_nat(List.length recRecords));W(Z.of_nat params);ownerBase;exprBase;flatBase;ctorNamesBase]))in *.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[11%nat]"store_fuel"[]_ initial[]signal last eq_refl Body)
 as[values[after[Call Tail]]].
 destruct(checker_store_fuel fuel initial values after Call)as[After Values];subst after values.
 destruct(checker_inductive_tail_order names levels lists graph persistent scratch fuel(setLocs initial[11%nat][storeFuel(heap initial)])typeRecords ctorRecords recRecords params typeNames types ctorNames listed handles nameHandles levelHandles raw signal last
 State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned NameSource TypeSource CtorSource ListedSource FlatCount TypeBound CtorBound RecBound ParamsBound eq_refl eq_refl eq_refl eq_refl Tail)
 as(After & FinalTypes & FinalCtors & FinalRecs & output & ordered & pointers & middle & Signal & Protected & Frame & Ordered & Pointers & Prefix & OrderCount & Checked).
 subst signal final;cbn[retVal initial setLocs setLoc heap locals localsInit nth Nat.eqb hd tl]in Returned,After,FinalTypes,FinalCtors,FinalRecs,Protected,Frame,Pointers|-*.
 split;[exact Locals|split;[exact After|split;[exact FinalTypes|split;[exact FinalCtors|split;[exact FinalRecs|]]]]].
 exists output,ordered,pointers,middle;split;[exact Returned|split;[exact Protected|split;[exact Frame|split;[exact Ordered|split;[exact Pointers|split;[exact Prefix|split;[exact OrderCount|exact Checked]]]]]]].
Qed.
Print Assumptions checker_inductive_tail.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_tail')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@TAIL@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveTail.v').write_text(text)
 print('Generated exact original whole validator-tail source composition.')
if __name__=='__main__':main()
