#!/usr/bin/env python3
"""Compose actual constructor ordering, expected-K, and recursor checks."""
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
Local Opaque AguaCheckerSourceProgram exec invoke.
From ConLeche Require Import AguaLFrontInductiveKInputs AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveCtorVector AguaLTemporaryLevelMemory AguaLTemporaryLevelInductiveVectors AguaCheckerFrontInductiveKRetained AguaCheckerFrontInductiveTailRecs.
Import AguaLFrontInductiveKInputs AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveCtorVector AguaLTemporaryLevelMemory AguaLTemporaryLevelInductiveVectors AguaCheckerFrontInductiveKRetained AguaCheckerFrontInductiveTailRecs.
From ConLeche Require Import AguaLFrontInductiveWorkCode AguaLWordStoreFrame AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderProtected AguaLFrontInductiveVectorOwnership AguaLFrontInductiveCtorLimits AguaLFrontInductiveMapSource AguaCheckerFrontInductiveOrder AguaCheckerFrontInductiveTailK.
Import AguaLFrontInductiveWorkCode AguaLWordStoreFrame AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderProtected AguaLFrontInductiveVectorOwnership AguaLFrontInductiveCtorLimits AguaLFrontInductiveMapSource AguaCheckerFrontInductiveOrder AguaCheckerFrontInductiveTailK.
Theorem checker_inductive_tail_order names levels lists graph persistent scratch fuel s typeRecords ctorRecords recRecords params
 typeNames types ctorNames listed handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)(locals s 0)typeRecords->CtorVector(heap s)(locals s 2)ctorRecords->RecVector(heap s)(locals s 4)recRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 NameVector(heap s)(locals s 7)typeNames->VectorOwned(heap s)(locals s 7)(List.length typeNames)->
 ExprVector levels(heap s)(locals s 8)types->VectorOwned(heap s)(locals s 8)(List.length types)->
 NameVector(heap s)(locals s 9)(List.concat listed)->VectorOwned(heap s)(locals s 9)(List.length(List.concat listed))->
 NameVector(heap s)(locals s 10)ctorNames->VectorOwned(heap s)(locals s 10)(List.length ctorNames)->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(typeCV record)))typeRecords=inr typeNames->
 ExportC.mapM(fun record=>ExportC.expr(ExportC.stateLk raw)(cvType(typeCV record)))typeRecords=inr types->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(ctorCV record)))ctorRecords=inr ctorNames->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name(ExportC.stateLk raw))(typeCtors record))typeRecords=inr listed->
 List.length(List.concat listed)=List.length ctorNames->Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat params<1000000000000000000->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length ctorRecords))->locals s 5=W(Z.of_nat(List.length recRecords))->locals s 6=W(Z.of_nat params)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viTailAfterFuel s=Ok(signal,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)(locals s 0)typeRecords/\CtorVector(heap final)(locals s 2)ctorRecords/\RecVector(heap final)(locals s 4)recRecords/\
 exists output ordered pointers middle,signal=Returned[output]/\OrderProtected(heap s)middle output(List.length ctorRecords)/\TemporaryLevelFrame middle(heap final)/\
 ExportC.orderCtors(ExportC.stateLk raw)params ctorNames ctorRecords typeNames listed=inr ordered/\
 Forall2(CtorPointer(locals s 2)ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords/\
 let selected:=if existsb nestedType typeRecords then []else recRecords in
 ExportC.mapM(ExportC.validateRec(ExportC.stateLk raw)params(List.length typeRecords)(List.length ordered)(ExportC.kExpected types listed ordered)typeNames types)selected=inr(repeat tt(List.length selected)).
Proof.
 intros State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned CtorNames CtorNamesOwned NameSource TypeSource CtorSource ListedSource FlatCount TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount Params Run.
 assert(Args:evalArgs[Var 0;Var 1;Var 7;Var 9;Var 10;Var 2;Var 3;Var 11;Var 6]s=
 Ok[locals s 0;W(Z.of_nat(List.length typeRecords));locals s 7;locals s 9;locals s 10;locals s 2;W(Z.of_nat(List.length ctorRecords));locals s 11;W(Z.of_nat params)]).
 { cbn[evalArgs evalE bind];rewrite TypeCount,CtorCount,Params;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[12%nat]"vi_order"[Var 0;Var 1;Var 7;Var 9;Var 10;Var 2;Var 3;Var 11;Var 6]_ s
 [locals s 0;W(Z.of_nat(List.length typeRecords));locals s 7;locals s 9;locals s 10;locals s 2;W(Z.of_nat(List.length ctorRecords));locals s 11;W(Z.of_nat params)]signal final Args Run)
 as[values[after[Call Tail]]].
 destruct(checker_inductive_order names levels lists graph persistent scratch fuel s params(locals s 11)(locals s 0)typeRecords(locals s 7)typeNames(locals s 9)listed(locals s 10)ctorNames(locals s 2)ctorRecords handles nameHandles levelHandles raw values after
 State Closed Ready Types Ctors CtorLimits Names NamesOwned Flat FlatOwned CtorNames CtorNamesOwned NameSource CtorSource ListedSource FlatCount TypeBound CtorBound ParamsBound Call)
 as[Locals[After[TypesAfter[CtorsAfter[output[ordered[pointers[Values[Protected[Ordered[Pointers[Prefix[OrderedCount Records]]]]]]]]]]]]];subst values.
 pose proof(order_input_recs _ _ _ _ _ _ Protected Recs)as RecsAfter.
 pose proof(order_input_names names levels lists graph persistent scratch(heap s)(heap after)output(List.length ctorRecords)handles nameHandles levelHandles raw(locals s 7)typeNames Protected State NamesOwned Names)as NamesAfter.
 pose proof(order_input_expressions names levels lists graph persistent scratch(heap s)(heap after)output(List.length ctorRecords)handles nameHandles levelHandles raw(locals s 8)types Protected State ExprOwned Exprs)as ExprsAfter.
 pose proof(source_map_length _ _ _ NameSource)as NameLength;pose proof(source_map_length _ _ _ TypeSource)as TypeLength;pose proof(source_map_length _ _ _ CtorSource)as CtorLength.
 pose proof(source_listed_counts _ _ _ ListedSource)as Counts.
 assert(PointerCount:List.length pointers=List.length(List.concat listed))by(pose proof(paired_length _ _ _ Pointers);lia).
 destruct after as[memory registers];cbn[heap locals]in Locals,After,TypesAfter,CtorsAfter,RecsAfter,NamesAfter,ExprsAfter,Protected,Prefix;subst registers.
 destruct(checker_inductive_tail_k names levels lists graph persistent scratch fuel(setLocs(AguaL.State memory(locals s))[12%nat][output])typeRecords(locals s 2)ctorRecords recRecords params typeNames types listed pointers ordered handles nameHandles levelHandles raw signal final
 After Closed TypesAfter CtorsAfter RecsAfter RecLimits NamesAfter ExprsAfter ltac:(lia)ltac:(lia)Counts Pointers Prefix PointerCount OrderedCount RecBound TypeBound CtorBound ParamsBound TypeCount CtorCount RecCount Params Tail)
 as[Frame[FinalState[Signal Checked]]].
 cbn[heap setLocs setLoc locals Nat.eqb hd tl]in Frame,Signal.
 split;[exact FinalState|split;[exact(temporary_level_type_vector _ _ _ _ Frame TypesAfter)|split;[exact(temporary_level_ctor_vector _ _ _ _ Frame CtorsAfter)|split;[exact(temporary_level_rec_vector _ _ _ _ Frame RecsAfter)|]]]].
 exists output,ordered,pointers,memory;split;[exact Signal|split;[exact Protected|split;[exact Frame|split;[exact Ordered|split;[exact Pointers|split;[exact(temporary_level_order_prefix _ _ _ _ Frame Prefix)|split;[exact OrderedCount|exact Checked]]]]]]].
Qed.
Print Assumptions checker_inductive_tail_order.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveTailOrder.v').write_text(TEXT)
 print('Generated actual constructor ordering to expected-K and recursor composition.')
if __name__=='__main__':main()
