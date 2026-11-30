#!/usr/bin/env python3
"""Bind the entire original inductive validator to its exact source result."""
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
From ConLeche Require Import AguaCheckerFrontInductiveValidationBody @PARTS@.
Theorem checker_inductive_validation_definition:AguaCheckerSourceFn@INDEX@=exactValidateInd.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_validation_lookup:lookup AguaCheckerSourceProgram "validate_ind_d"=Some exactValidateInd.
Proof. rewrite <-checker_inductive_validation_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_validation names levels lists graph persistent scratch fuel s typeBase typeRecords ctorBase ctorRecords recBase recRecords
 handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->WorkReady(heap s)71->
 TypeVector(heap s) typeBase typeRecords->CtorVector(heap s) ctorBase ctorRecords->RecVector(heap s) recBase recRecords->Forall TypeLimits typeRecords->Forall CtorLimits ctorRecords->Forall RecLimits recRecords->
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat(List.length ctorRecords)<wordModulus->Z.of_nat(List.length recRecords)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"validate_ind_d"[typeBase;W(Z.of_nat(List.length typeRecords));ctorBase;W(Z.of_nat(List.length ctorRecords));recBase;W(Z.of_nat(List.length recRecords))]s=Ok(returned,final)->
 locals final=locals s/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final) typeBase typeRecords/\CtorVector(heap final) ctorBase ctorRecords/\RecVector(heap final) recBase recRecords/\
 exists output ordered pointers,returned=[output;W(Z.of_nat(firstTypeParams typeRecords))]/\
 ExportC.validateInd(ExportC.stateLk raw)typeRecords ctorRecords recRecords=inr(ordered,firstTypeParams typeRecords)/\
 Forall2(CtorPointer ctorBase ctorRecords)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length ordered=List.length ctorRecords.
Proof.
 intros State Closed Ready Types Ctors Recs TypeLimits CtorLimits RecLimits TypeBound CtorBound RecBound Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactValidateInd)in Run;[|exact checker_inductive_validation_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactValidateInd)with viValidateBody in Body.
 set(initial:=AguaL.State(heap s)(localsInit[typeBase;W(Z.of_nat(List.length typeRecords));ctorBase;W(Z.of_nat(List.length ctorRecords));recBase;W(Z.of_nat(List.length recRecords))]))in *.
 destruct(checker_inductive_validation_body names levels lists graph persistent scratch fuel initial typeRecords ctorRecords recRecords handles nameHandles levelHandles raw signal last
 State Closed Ready Types Ctors Recs TypeLimits CtorLimits RecLimits TypeBound CtorBound RecBound eq_refl eq_refl eq_refl Body)
 as(After & FinalTypes & FinalCtors & FinalRecs & output & ordered & pointers & Signal & Source & Pointers & Prefix & Count).
 subst signal final;cbn[retVal initial heap locals localsInit nth Nat.eqb hd tl]in Returned,After,FinalTypes,FinalCtors,FinalRecs,Pointers|-*.
 split;[exact Locals|split;[exact After|split;[exact FinalTypes|split;[exact FinalCtors|split;[exact FinalRecs|]]]]].
 exists output,ordered,pointers;split;[exact Returned|split;[exact Source|split;[exact Pointers|split;assumption]]].
Qed.
Print Assumptions checker_inductive_validation.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='validate_ind_d')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveValidation.v').write_text(text)
 print('Generated exact original whole inductive validator source composition.')
if __name__=='__main__':main()
