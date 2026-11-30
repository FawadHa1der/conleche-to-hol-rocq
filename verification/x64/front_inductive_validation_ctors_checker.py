#!/usr/bin/env python3
"""Compose actual constructor-name mapping with validator checks and tail."""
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
From ConLeche Require Import AguaLArenaMemory AguaLFrontInductiveWorkSegment AguaLFrontInductiveMapCode AguaLFrontInductiveVectorLifetime AguaCheckerFrontInductiveMapColumns AguaCheckerFrontInductiveListed AguaCheckerFrontInductiveValidationNodup.
Import AguaLArenaMemory AguaLFrontInductiveWorkSegment AguaLFrontInductiveMapCode AguaLFrontInductiveVectorLifetime.
Theorem checker_inductive_validation_ctors names levels lists graph persistent scratch fuel s typeRecords ctorRecords recRecords
 typeNames types listed handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)(locals s 0)typeRecords->CtorVector(heap s)(locals s 2)ctorRecords->RecVector(heap s)(locals s 4)recRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 NameVector(heap s)(locals s 7)typeNames->VectorOwned(heap s)(locals s 7)(List.length typeNames)->
 ExprVector levels(heap s)(locals s 8)types->VectorOwned(heap s)(locals s 8)(List.length types)->
 NameVector(heap s)(locals s 9)(List.concat listed)->VectorOwned(heap s)(locals s 9)(List.length(List.concat listed))->
 existsb typeIsUnsafe typeRecords=false->forallb(Nat.eqb(firstTypeParams typeRecords))(map typeNumParams typeRecords)=true->
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(typeCV record)))typeRecords=inr typeNames->
 ExportC.mapM(fun record=>ExportC.expr(ExportC.stateLk raw)(cvType(typeCV record)))typeRecords=inr types->
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name(ExportC.stateLk raw))(typeCtors record))typeRecords=inr listed->
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->Z.of_nat(firstTypeParams typeRecords)<1000000000000000000->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length ctorRecords))->locals s 5=W(Z.of_nat(List.length recRecords))->locals s 6=W(Z.of_nat(firstTypeParams typeRecords))->
 locals s 11=W(Z.of_nat(List.length(List.concat listed)))->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viValidateCtors s=Ok(signal,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)(locals s 0)typeRecords/\CtorVector(heap final)(locals s 2)ctorRecords/\RecVector(heap final)(locals s 4)recRecords/\
 exists output ordered pointers,signal=Returned[output;W(Z.of_nat(firstTypeParams typeRecords))]/\
 ExportC.validateInd(ExportC.stateLk raw)typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords)/\
 Forall2(CtorPointer(locals s 2)ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords.
Proof.
 intros State Closed Ready Types Ctors Recs CtorLimits RecLimits Names NamesOwned Exprs ExprOwned Flat FlatOwned Safe Agree NameSource TypeSource ListedSource TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount Params FlatCount Run.
 assert(Args:evalArgs[Var 2;Var 3;Const(W 10);Const(W 0);Const(W 0)]s=Ok[locals s 2;W(Z.of_nat(List.length ctorRecords));W 10;W 0;viMapKind false]).
 { cbn[evalArgs evalE bind viMapKind];rewrite CtorCount;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[10%nat;12%nat]"vi_map"[Var 2;Var 3;Const(W 10);Const(W 0);Const(W 0)]_ s
 [locals s 2;W(Z.of_nat(List.length ctorRecords));W 10;W 0;viMapKind false]signal final Args Run)as[values[after[Call Tail]]].
 destruct(checker_inductive_map_ctor_names names levels lists graph persistent scratch fuel s(locals s 2)ctorRecords values after handles nameHandles levelHandles raw State Ready Ctors CtorBound Call)
 as[Locals[AfterState[AfterReady[output[ctorNames[vectorWords[Returned[CtorSource[Count[Vector[WordsCount[Segment[Frame Prefix]]]]]]]]]]]]].
 pose proof(checker_inductive_map_growth fuel s(locals s 2)(W(Z.of_nat(List.length ctorRecords)))(W 10)(W 0)(viMapKind false)values after output vectorWords Ready Call Returned Segment)as Growth.
 subst values.
 pose proof(type_vector_list_growth _ _ _ _ Types AfterReady Growth Prefix Frame)as TypesAfter.
 pose proof(ctor_vector_list_frame _ _ _ _ Ctors Frame)as CtorsAfter.
 pose proof(rec_vector_list_growth _ _ _ _ Recs AfterReady Growth Prefix Frame)as RecsAfter.
 pose proof(owned_name_vector_retained names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw _ _ State AfterState NamesOwned Names Prefix)as NamesAfter.
 pose proof(owned_expression_vector_retained names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw _ _ State AfterState ExprOwned Exprs Prefix)as ExprsAfter.
 pose proof(owned_name_vector_retained names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw _ _ State AfterState FlatOwned Flat Prefix)as FlatAfter.
 pose proof(vector_owned_segment _ _ _ AfterReady Segment)as CtorOwned;rewrite WordsCount in CtorOwned.
 pose proof(vector_owned_growth _ _ _ _ NamesOwned AfterReady Growth)as NamesOwnedAfter.
 pose proof(vector_owned_growth _ _ _ _ ExprOwned AfterReady Growth)as ExprOwnedAfter.
 pose proof(vector_owned_growth _ _ _ _ FlatOwned AfterReady Growth)as FlatOwnedAfter.
 assert(Result:=checker_inductive_validation_nodup names levels lists graph persistent scratch fuel(setLocs after[10%nat;12%nat][output;W(Z.of_nat(List.length ctorRecords))])typeRecords ctorRecords recRecords typeNames types ctorNames listed handles nameHandles levelHandles raw signal final).
 cbn[setLocs setLoc heap locals hd tl Nat.eqb]in Result.
 rewrite Locals in Result.
 exact(Result AfterState Closed AfterReady TypesAfter CtorsAfter RecsAfter CtorLimits RecLimits NamesAfter NamesOwnedAfter ExprsAfter ExprOwnedAfter FlatAfter FlatOwnedAfter Vector CtorOwned Safe Agree NameSource TypeSource CtorSource ListedSource TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount Params FlatCount Tail).
Qed.
Print Assumptions checker_inductive_validation_ctors.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveValidationCtors.v').write_text(TEXT)
 print('Generated original validator constructor-name mapping composition.')
if __name__=='__main__':main()
