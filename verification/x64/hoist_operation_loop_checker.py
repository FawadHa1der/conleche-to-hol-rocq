#!/usr/bin/env python3
"""Bind the exact hoist_targets_go literal to its actual operation-call trace."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    index = next(i for i, function in enumerate(functions) if function[0] == 'hoist_targets_go')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistOperationLoop AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLHoistOperationLoop.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_operation_loop_definition:AguaCheckerSourceFn{index:04d}=exactLoop "hoist_targets_go" "nat_op_record" "nat_op_deps" "hoist_deps".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_operation_loop_lookup:lookup AguaCheckerSourceProgram "hoist_targets_go"=Some(exactLoop "hoist_targets_go" "nat_op_record" "nat_op_deps" "hoist_deps").
Proof. rewrite <-checker_hoist_operation_loop_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_operation_loop_trace fuel order count target stack index s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_targets_go"[order;count;target;stack;index]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\
 OperationRun AguaCheckerSourceProgram "nat_op_record" "nat_op_deps" "hoist_deps" order count target stack index(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_targets_go" "nat_op_record" "nat_op_deps" "hoist_deps"
 order count target stack index s values final checker_hoist_operation_loop_lookup Run).
Qed.
Print Assumptions checker_hoist_operation_loop_trace.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOperationLoop.v').write_text(text)
    print('Generated exact hoist_targets_go literal and actual operation-call trace.')


if __name__ == '__main__':
    main()
