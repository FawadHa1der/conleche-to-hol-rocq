#!/usr/bin/env python3
'Instantiate the actual constructor-ordering check from protected parsed source inputs.'
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend ExportC X64Words AguaL AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontNameMeaning
 AguaLFrontInductiveCtorLimits AguaLFrontInductiveCtorVector AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveCtorSource
 AguaLFrontInductiveVectorOwnership AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract
 AguaCheckerFrontInductiveCtorCheck AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontNameMeaning
 AguaLFrontInductiveCtorLimits AguaLFrontInductiveCtorVector AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveCtorSource
 AguaLFrontInductiveVectorOwnership AguaLFrontInductiveOrderInputs AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_order_ctor names levels lists graph persistent scratch original output params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch original handles nameHandles levelHandles raw->nameScratchOpen names=false->
 NameVector original nameBase ctorNames->VectorOwned original nameBase(List.length ctorNames)->CtorVector original ctorBase records->Forall CtorLimits records->
 List.length ctorNames=List.length records->Z.of_nat(List.length ctorNames)<wordModulus->Z.of_nat params<1000000000000000000->
 OrderCtorCorrect AguaCheckerSourceProgram(ExportC.stateLk raw)params budget nameBase ctorNames ctorBase records original output.
Proof.
 intros State Closed Names Owned Records Limits Length CountBound ParamsBound fuel s target name ordinal ownerHandle owner returned final Protected Target Owner OrdinalBound Run.
 destruct(checker_inductive_ctor_check names levels lists graph persistent scratch fuel s target name ordinal ownerHandle owner params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw returned final
 (order_input_state names levels lists graph persistent scratch original(heap s)output(List.length ctorNames)handles nameHandles levelHandles raw Protected State)
 Closed Target Owner
 (order_input_names names levels lists graph persistent scratch original(heap s)output(List.length ctorNames)handles nameHandles levelHandles raw nameBase ctorNames Protected State Owned Names)
 (order_input_ctors original(heap s)output(List.length ctorNames)ctorBase records Protected Records)
 Limits Length CountBound OrdinalBound ParamsBound Run)
 as[Final[index[record[Returned[Record[Selected[Index[OwnerChecked Fields]]]]]]]].
 split;[exact Final|exists(ctorAddress ctorBase index),record;split;[exact Returned|split]].
 - exists index;split;[reflexivity|exact Record].
 - eapply checked_constructor_single;[exact Selected|exact Index|exact OwnerChecked|exact Fields].
Qed.
Print Assumptions checker_inductive_order_ctor.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveOrderCtor.v').write_text(TEXT)
 print('Generated protected original constructor-check instance for the ordering loop.')
if __name__=='__main__':main()
