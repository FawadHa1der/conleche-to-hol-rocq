#!/usr/bin/env python3
"""Retain the full outer operation state across the original recognition call."""
import argparse
from pathlib import Path

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax CoreNative X64Words AguaL AguaLFrontNameMeaning AguaLArenaNameGraph
 AguaLHoistEnvironment AguaLHoistOperationState AguaCheckerReservedNameValues AguaCheckerNatRecordSource
 AguaCheckerNatRecordAllocation AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLFrontNameMeaning AguaLHoistEnvironment AguaLHoistOperationState.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_operation_record names levels lists graph nameTable order target stack total declarations
 sourceIndex targets table seen fuel query name s values final:
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex targets table seen(heap s)->
 AguaLArenaNameGraph.nameScratchOpen names=false->FrontNameMeaning(heap s)query name->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_op_record"[query]s=Ok(values,final)->
 values=[if(Syntax.Name_mem name CoreNative.natDivModNames||Syntax.Name_mem name CoreNative.natOpNames)then W 1 else W 0]/\
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex targets table seen(heap final).
Proof.
 intros State Closed Query Call.
 destruct State as[Env Ready Note Pins Frontier Bounds].
 pose proof(proj1(checker_nat_record_source names fuel query name s values final
  (environment_names _ _ _ _ _ _ _ _ _ _ _ Env)Closed Pins Query Call))as Values.
 split;[exact Values|].
 apply(AguaLHoistOperationState.allocation names levels lists graph nameTable checkerReservedPrimaryNames
  order target stack total declarations sourceIndex targets table seen(heap s)(heap final)).
 - exact(checker_nat_record_allocation fuel query s values final Call).
 - constructor;assumption.
Qed.
Print Assumptions checker_hoist_operation_record.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOperationRecord.v').write_text(TEXT)
    print('Generated exact recognition call state retention; no compiler invoked.')

if __name__ == '__main__':
    main()
