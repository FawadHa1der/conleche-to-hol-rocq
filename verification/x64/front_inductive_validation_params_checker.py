#!/usr/bin/env python3
"""Derive common parameters and their actual parser bound before validator maps."""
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
From ConLeche Require Import AguaCheckerFrontInductiveValidationCtors.
From ConLeche Require Import AguaCheckerFrontInductiveValidationListed.
From ConLeche Require Import AguaCheckerFrontInductiveValidationTypes.
From ConLeche Require Import AguaLFrontInductiveTypeLimits AguaCheckerInductiveNparams AguaCheckerFrontInductiveValidationNames.
Import AguaLFrontInductiveTypeLimits.
Theorem checker_inductive_validation_params names levels lists graph persistent scratch fuel s typeRecords ctorRecords recRecords
 handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)(locals s 0)typeRecords->CtorVector(heap s)(locals s 2)ctorRecords->RecVector(heap s)(locals s 4)recRecords->Forall TypeLimits typeRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 existsb typeIsUnsafe typeRecords=false->
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length ctorRecords))->locals s 5=W(Z.of_nat(List.length recRecords))->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viValidateParams s=Ok(signal,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)(locals s 0)typeRecords/\CtorVector(heap final)(locals s 2)ctorRecords/\RecVector(heap final)(locals s 4)recRecords/\
 exists output ordered pointers,signal=Returned[output;W(Z.of_nat(firstTypeParams typeRecords))]/\
 ExportC.validateInd(ExportC.stateLk raw)typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords)/\
 Forall2(CtorPointer(locals s 2)ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords.
Proof.
 intros State Closed Ready Types Ctors Recs TypeLimits CtorLimits RecLimits Safe TypeBound CtorBound RecBound TypeCount CtorCount RecCount Run.
 assert(Args:evalArgs[Var 0;Var 1]s=Ok[locals s 0;W(Z.of_nat(List.length typeRecords))]).
 { cbn[evalArgs evalE bind];rewrite TypeCount;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[6%nat]"vi_nparams"[Var 0;Var 1]_ s
 [locals s 0;W(Z.of_nat(List.length typeRecords))]signal final Args Run)as[values[after[Call Tail]]].
 destruct(checker_inductive_nparams_source fuel s(locals s 0)typeRecords values after Types TypeLimits TypeBound Call)as[After[Values[Agree ParamsBound]]];subst after values.
 exact(checker_inductive_validation_names names levels lists graph persistent scratch fuel(setLocs s[6%nat][W(Z.of_nat(firstTypeParams typeRecords))])typeRecords ctorRecords recRecords handles nameHandles levelHandles raw signal final
 State Closed Ready Types Ctors Recs CtorLimits RecLimits Safe Agree TypeBound CtorBound RecBound ParamsBound TypeCount CtorCount RecCount eq_refl Tail).
Qed.
Print Assumptions checker_inductive_validation_params.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveValidationParams.v').write_text(TEXT)
 print('Generated original validator parameter scan composition.')
if __name__=='__main__':main()
