#!/usr/bin/env python3
"""Derive the source operation update from the actual recognition branch."""
import argparse
from pathlib import Path

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax CoreNative NatOperationChecks SourceNatDepsRecognition SourceUsedConstants SourceHoistTargets
 X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLFrontNameMeaning AguaLHoistFrame AguaLHoistNamesFrame
 AguaLHoistEnvironment AguaLHoistOperationSelected AguaLHoistOperationRecognize AguaLHoistOperationState AguaLAllocationFrame
 AguaCheckerReservedNameValues AguaCheckerNatRecordAllocation AguaCheckerHoistOperationRecord
 AguaCheckerHoistOperationCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLHoistFrame AguaLHoistEnvironment
 AguaLHoistOperationSelected AguaLHoistOperationRecognize AguaLHoistOperationState AguaLAllocationFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb readWord.
Theorem checker_hoist_operation_recognized names levels lists graph nameTable order target stack total declarations
 index sourceIndex address declaration targets before after table seen:
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex targets table seen before->AguaLArenaNameGraph.nameScratchOpen names=false->
 Selected before address declaration->readWord before(tier0 67)address=W 2->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->
 Recognized AguaCheckerSourceProgram "nat_op_record" "nat_op_deps" "hoist_deps" index order target stack address before after->
 exists finalTable finalSeen,
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex(SourceHoistTargets.record declarations sourceIndex targets declaration)finalTable finalSeen after/\
 HoistFrame before after.
Proof.
 intros State Closed Selected Tag Index Bound Trace.
 destruct declaration as[cv|cv value hint|cv value|cv value|kind|block number|kind cv];
 cbn[AguaLHoistOperationSelected.Selected]in Selected;try(destruct Selected as[Not _];contradiction).
 destruct Selected as[_ Name].
 assert(Operation:SourceUsedConstants.operation(DeclDefn cv value hint)=
  (if Syntax.Name_mem(cv_name cv)CoreNative.natDivModNames||Syntax.Name_mem(cv_name cv)CoreNative.natOpNames
   then Some(cv_name cv)else None))by reflexivity.
 destruct Trace as[fuel start query returned middle Query Call Guard|fuel start query returned middle final Query Call Guard Calls].
 - assert(Meaning:FrontNameMeaning(heap start)query(cv_name cv))by(rewrite Query;exact Name).
   destruct(checker_hoist_operation_record names levels lists graph nameTable order target stack total declarations
    sourceIndex targets table seen fuel query(cv_name cv)start returned middle State Closed Meaning Call)
    as[Values MiddleState];subst returned.
   destruct(Syntax.Name_mem(cv_name cv)CoreNative.natDivModNames||Syntax.Name_mem(cv_name cv)CoreNative.natOpNames)
    eqn:Chosen;cbn[hd]in Guard.
   + vm_compute in Guard;discriminate.
   + exists table,seen;split.
     * unfold SourceHoistTargets.record;rewrite Operation;exact MiddleState.
     * exact(allocation_hoist _ _(checker_nat_record_allocation fuel query start _ middle Call)).
 - assert(Meaning:FrontNameMeaning(heap start)query(cv_name cv))by(rewrite Query;exact Name).
   destruct(checker_hoist_operation_record names levels lists graph nameTable order target stack total declarations
    sourceIndex targets table seen fuel query(cv_name cv)start returned middle State Closed Meaning Call)
    as[Values MiddleState];subst returned.
   destruct(Syntax.Name_mem(cv_name cv)CoreNative.natDivModNames||Syntax.Name_mem(cv_name cv)CoreNative.natOpNames)
    eqn:Chosen;cbn[hd]in Guard.
   2:{ vm_compute in Guard;discriminate. }
   pose proof(checker_nat_record_allocation fuel query start _ middle Call)as Allocation.
   assert(MiddleMeaning:FrontNameMeaning(heap middle)query(cv_name cv)).
   { exact(AguaLHoistNamesFrame.name names(heap start)(heap middle)query(cv_name cv)(allocation_hoist _ _ Allocation)
      (environment_names _ _ _ _ _ _ _ _ _ _ _(retained_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ State))Meaning). }
   destruct MiddleState as[Env Ready Note Pins Frontier Bounds].
   destruct(checker_hoist_operation_calls names levels lists graph nameTable order target stack total declarations
    index sourceIndex query(cv_name cv)targets(heap middle)final table seen Calls Env Ready Note Closed Pins MiddleMeaning
    (SourceNatDepsRecognition.nonempty(cv_name cv)Chosen)Frontier Bounds Index Bound)
    as[finalTable[finalSeen[FinalEnv[FinalReady[FinalNote[FinalPins[FinalFrontier[FinalBounds Frame]]]]]]]].
   exists finalTable,finalSeen;split.
   + unfold SourceHoistTargets.record;rewrite Operation;constructor;assumption.
   + exact(AguaLHoistFrame.trans _ _ _(allocation_hoist _ _ Allocation)Frame).
Qed.
Print Assumptions checker_hoist_operation_recognized.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOperationRecognized.v').write_text(TEXT)
    print('Generated actual recognition branch to source record update; no compiler invoked.')

if __name__ == '__main__':
    main()
