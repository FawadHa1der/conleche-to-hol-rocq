#!/usr/bin/env python3
"""Connect the original hoist_targets_go recursion to the exact source scan."""
import argparse
from pathlib import Path

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistTargets SourceHoistOperationSuffix X64Words AguaL AguaLArenaNameGraph
 AguaLHoistFrame AguaLHoistEnvironment AguaLHoistOperationLoop AguaLHoistOperationState
 AguaCheckerReservedNameValues AguaCheckerHoistOperationArmSource AguaCheckerHoistOperationLoop AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLHoistFrame AguaLHoistEnvironment AguaLHoistOperationLoop AguaLHoistOperationState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_hoist_operation_run_source names levels lists graph nameTable order target stack total declarations
 index before after:
 OperationRun AguaCheckerSourceProgram "nat_op_record" "nat_op_deps" "hoist_deps" order total target stack index before after->
 forall sourceIndex targets table seen,
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  sourceIndex targets table seen before->AguaLArenaNameGraph.nameScratchOpen names=false->
 U index=Z.of_nat sourceIndex->(sourceIndex<=List.length declarations)%nat->
 exists finalTable finalSeen,
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  (List.length declarations)(SourceHoistTargets.scan declarations sourceIndex(skipn sourceIndex declarations)targets)
  finalTable finalSeen after/\HoistFrame before after.
Proof.
 intro Trace;induction Trace as[index m Done|index before middle after Earlier Action Tail IH];
 intros sourceIndex targets table seen State Closed Index Range.
 - assert(End:sourceIndex=List.length declarations).
   { pose proof(environment_total _ _ _ _ _ _ _ _ _ _ _(retained_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ State));lia. }
   subst sourceIndex;rewrite(SourceHoistOperationSuffix.finished declarations(List.length declarations)targets ltac:(lia)).
   exists table,seen;split;[exact State|apply AguaLHoistFrame.refl].
 - assert(Inside:(sourceIndex<List.length declarations)%nat).
   { pose proof(environment_total _ _ _ _ _ _ _ _ _ _ _(retained_environment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ State));lia. }
   destruct(nth_error declarations sourceIndex)as[declaration|]eqn:Found.
   2:{ apply nth_error_None in Found;lia. }
   destruct(checker_hoist_operation_arm names levels lists graph nameTable order target stack total declarations
    index sourceIndex declaration targets before middle table seen State Closed Index Found Inside Action)
    as[nextTable[nextSeen[Middle Frame]]].
   pose proof(AguaLHoistOperationState.advance names levels lists graph nameTable checkerReservedPrimaryNames
    order target stack total declarations sourceIndex(SourceHoistTargets.record declarations sourceIndex targets declaration)
    nextTable nextSeen middle Middle)as NextState.
   assert(NextIndex:U(add index(W 1))=Z.of_nat(Datatypes.S sourceIndex)).
   { rewrite add_unsigned,Index;replace(U(W 1))with 1 by reflexivity.
     rewrite Z.mod_small;[lia|pose proof(U_range total);lia]. }
   destruct(IH(Datatypes.S sourceIndex)(SourceHoistTargets.record declarations sourceIndex targets declaration)
    nextTable nextSeen NextState Closed NextIndex ltac:(lia))as[finalTable[finalSeen[Final FinalFrame]]].
   rewrite(SourceHoistOperationSuffix.step declarations sourceIndex declaration targets Found).
   exists finalTable,finalSeen;split;[exact Final|exact(AguaLHoistFrame.trans before middle after Frame FinalFrame)].
Qed.
Theorem checker_hoist_operation_source names levels lists graph nameTable order target stack total declarations
 fuel s values final table seen:
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  0(repeat None(List.length declarations))table seen(heap s)->AguaLArenaNameGraph.nameScratchOpen names=false->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_targets_go"[order;total;target;stack;W 0]s=Ok(values,final)->
 exists finalTable finalSeen,values=[W 0]/\locals final=locals s/\
 Retained names levels lists graph nameTable checkerReservedPrimaryNames order target stack total declarations
  (List.length declarations)(SourceHoistTargets.targets declarations)finalTable finalSeen(heap final)/\
 HoistFrame(heap s)(heap final).
Proof.
 intros State Closed Call.
 destruct(checker_hoist_operation_loop_trace fuel order total target stack(W 0)s values final Call)
  as[Values[Locals Trace]].
 destruct(checker_hoist_operation_run_source names levels lists graph nameTable order target stack total declarations
  (W 0)(heap s)(heap final)Trace 0(repeat None(List.length declarations))table seen State Closed eq_refl ltac:(lia))
  as[finalTable[finalSeen[Final Frame]]].
 exists finalTable,finalSeen;exact(conj Values(conj Locals(conj Final Frame))).
Qed.
Print Assumptions checker_hoist_operation_run_source.
Print Assumptions checker_hoist_operation_source.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOperationSource.v').write_text(TEXT)
    print('Generated actual outer operation loop to source scan composition; no compiler invoked.')

if __name__ == '__main__':
    main()
