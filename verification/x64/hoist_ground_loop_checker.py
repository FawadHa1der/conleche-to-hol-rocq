#!/usr/bin/env python3
"""Bind the exact hoist_deps literal to its ordered dependency-call trace."""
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
    index = next(i for i, function in enumerate(functions) if function[0] == 'hoist_deps')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistGroundLoop AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLHoistGroundLoop.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_hoist_ground_loop_definition:AguaCheckerSourceFn{index:04d}=exactDeps "hoist_deps" "hoist_ix" "hoist_closure".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_ground_loop_lookup:lookup AguaCheckerSourceProgram "hoist_deps"=Some(exactDeps "hoist_deps" "hoist_ix" "hoist_closure").
Proof. rewrite <-checker_hoist_ground_loop_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_ground_loop_trace fuel index base count position order target stack s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps"[index;base;count;position;order;target;stack]s=Ok(values,final)->
 values=[W 0]/\\locals final=locals s/\\
 GroundRun AguaCheckerSourceProgram "hoist_ix" "hoist_closure" index base count order target stack position(heap s)(heap final).
Proof.
 intro Run;exact(execution AguaCheckerSourceProgram fuel "hoist_deps" "hoist_ix" "hoist_closure"
 index base count position order target stack s values final checker_hoist_ground_loop_lookup Run).
Qed.
Print Assumptions checker_hoist_ground_loop_trace.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistGroundLoop.v').write_text(text)
    print('Generated exact hoist_deps literal and ordered dependency-call trace.')


if __name__ == '__main__':
    main()
