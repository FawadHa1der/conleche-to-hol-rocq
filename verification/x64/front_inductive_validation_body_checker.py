#!/usr/bin/env python3
"""Derive actual safety rejection and compose the complete validator body."""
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
From ConLeche Require Import AguaCheckerInductiveUnsafe AguaCheckerFrontInductiveValidationParams.
Theorem checker_inductive_validation_body names levels lists graph persistent scratch fuel s typeRecords ctorRecords recRecords
 handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s)(locals s 0)typeRecords->CtorVector(heap s)(locals s 2)ctorRecords->RecVector(heap s)(locals s 4)recRecords->Forall TypeLimits typeRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->
 locals s 1=W(Z.of_nat(List.length typeRecords))->locals s 3=W(Z.of_nat(List.length ctorRecords))->locals s 5=W(Z.of_nat(List.length recRecords))->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viValidateBody s=Ok(signal,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)(locals s 0)typeRecords/\CtorVector(heap final)(locals s 2)ctorRecords/\RecVector(heap final)(locals s 4)recRecords/\
 exists output ordered pointers,signal=Returned[output;W(Z.of_nat(firstTypeParams typeRecords))]/\
 ExportC.validateInd(ExportC.stateLk raw)typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords)/\
 Forall2(CtorPointer(locals s 2)ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords.
Proof.
 intros State Closed Ready Types Ctors Recs TypeLimits CtorLimits RecLimits TypeBound CtorBound RecBound TypeCount CtorCount RecCount Run.
 assert(Args:evalArgs[Var 0;Var 1;Const(W 0)]s=Ok[locals s 0;W(Z.of_nat(List.length typeRecords));W 0]).
 { cbn[evalArgs evalE bind];rewrite TypeCount;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[12%nat]"vi_unsafe"[Var 0;Var 1;Const(W 0)]_ s
 [locals s 0;W(Z.of_nat(List.length typeRecords));W 0]signal final Args Run)as[values[after[Call Tail]]].
 destruct(checker_inductive_unsafe_source fuel s(locals s 0)typeRecords values after Types TypeBound Call)as[After[Values Safe]];subst after values.
 exact(checker_inductive_validation_params names levels lists graph persistent scratch fuel(setLocs s[12%nat][W 0])typeRecords ctorRecords recRecords handles nameHandles levelHandles raw signal final
 State Closed Ready Types Ctors Recs TypeLimits CtorLimits RecLimits Safe TypeBound CtorBound RecBound TypeCount CtorCount RecCount Tail).
Qed.
Print Assumptions checker_inductive_validation_body.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveValidationBody.v').write_text(TEXT)
 print('Generated original complete validator body composition.')
if __name__=='__main__':main()
