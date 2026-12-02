#!/usr/bin/env python3
"""Bind the full original expression walk suffix to physical constructor dispatch."""
import argparse, hashlib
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
    index = next(i for i, f in enumerate(functions) if f[0] == 'hoist_walk')
    text = f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaHandleTagTable
 AguaLHoistWalkPrefix AguaLHoistWalkTailCode AguaLHoistWalkTail AguaCheckerHoistWalkPrefix
 AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaHandleTagTable
 AguaLHoistWalkPrefix AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_walk_tail_definition:checkerHoistWalkTail=walkTail arenaTagTable.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_walk_full_definition:AguaCheckerSourceFn{index:04d}=exactHoistWalk "hs_find" "hs_put"(walkTail arenaTagTable).
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_walk_tail node fuel s signal final:
 physicalExprView(heap s)(locals s 0)=Some node->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistWalkTail s=Ok(signal,final)->
 branchResult AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)node s signal final.
Proof. rewrite checker_hoist_walk_tail_definition;apply AguaLHoistWalkTail.tail. Qed.
Print Assumptions checker_hoist_walk_tail.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistWalkDispatch.v').write_text(text)
    print('Generated exact complete original hoist_walk suffix dispatch.')


if __name__ == '__main__':
    main()
