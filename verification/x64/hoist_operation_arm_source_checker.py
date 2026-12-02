#!/usr/bin/env python3
"""Match the actual selected operation arm to SourceHoistTargets.record."""
import argparse
from pathlib import Path

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax SourceUsedConstants SourceHoistTargets X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph
 AguaLHoistFrame AguaLHoistEnvironment AguaLHoistOrderedRows AguaLHoistCloseGo AguaLHoistOperationSelected
 AguaLHoistOperationArm AguaLHoistOperationState AguaCheckerReservedNameValues AguaCheckerHoistOperationRecognized
 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistEnvironment AguaLHoistOrderedRows AguaLHoistCloseGo
 AguaLHoistOperationSelected AguaLHoistOperationArm AguaLHoistOperationState.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W readWord eqb.
Theorem checker_hoist_operation_arm names levels lists graph nameTable order target stack total declarations
 index sourceIndex declaration targets before after table seen:
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex targets table seen before->AguaLArenaNameGraph.nameScratchOpen names=false->
 U index=Z.of_nat sourceIndex->nth_error declarations sourceIndex=Some declaration->
 (sourceIndex<List.length declarations)%nat->
 Action AguaCheckerSourceProgram "nat_op_record" "nat_op_deps" "hoist_deps" index order target stack
  (sourceRow before order index)before after->
 exists finalTable finalSeen,
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex(SourceHoistTargets.record declarations sourceIndex targets declaration)finalTable finalSeen after/\
 HoistFrame before after.
Proof.
 intros State Closed Index Found Bound Trace.
 pose proof(AguaLHoistOperationSelected.selected levels before order declarations index sourceIndex declaration
  (environment_rows _ _ _ _ _ _ _ _ _ _ _(retained_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ State))Index Found)as Selected.
 inversion Trace as[m Guard|start final Guard Recognized];subst.
 - destruct declaration;try(exists table,seen;split;[exact State|apply AguaLHoistFrame.refl]).
   cbn[AguaLHoistOperationSelected.Selected]in Selected;destruct Selected as[Tag Name].
   rewrite Tag,eqb_refl in Guard;discriminate.
 - apply eqb_spec in Guard.
   exact(checker_hoist_operation_recognized names levels lists graph nameTable order target stack total declarations
    index sourceIndex(sourceRow before order index)declaration targets before after table seen
    State Closed Selected Guard Index Bound Recognized).
Qed.
Print Assumptions checker_hoist_operation_arm.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOperationArmSource.v').write_text(TEXT)
    print('Generated actual operation arm to source record correspondence; no compiler invoked.')

if __name__ == '__main__':
    main()
