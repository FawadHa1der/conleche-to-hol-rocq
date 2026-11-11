#!/usr/bin/env python3
"""Identify and prove the original sort/succ derived-column preludes."""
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
    indices = {name: next(i for i, f in enumerate(functions) if f[0] == name)
               for name in ['sort_push', 'succ_push']}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({j // 32 for j in indices.values()}))
    text = f'''(** The complete actual inline derived-column readers, including literal
  tag bytes, checked counts/columns and scratch-open short-circuiting. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead
  AguaCheckerSourceData AguaCheckerSourceProgram {parts}.
Import AguaL AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead.
Unset Implicit Arguments.
'''
    for name, index in indices.items():
        text += f'''Definition checker_{name}_column_rest := match body AguaCheckerSourceFn{index:04d} with
  Seq _ rest=>rest | _=>Skip end.
Theorem checker_{name}_column_definition : body AguaCheckerSourceFn{index:04d}=
  Seq (levelColumnRead AguaCheckerSourceData0000) checker_{name}_column_rest.
Proof. vm_compute; reflexivity. Qed.
Local Opaque checker_{name}_column_rest AguaCheckerSourceProgram AguaCheckerSourceFn{index:04d}.
Theorem checker_{name}_column_execution fuel s r final :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) (body AguaCheckerSourceFn{index:04d}) s=Ok (r,final) ->
  exists mid,heap mid=heap s /\\ locals mid 5=levelHasParam AguaCheckerSourceData0000 (heap s) (locals s 1) /\\
    (forall j,(j<5)%nat -> locals mid j=locals s j) /\\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) checker_{name}_column_rest mid=Ok (r,final).
Proof.
  rewrite checker_{name}_column_definition.
  exact (level_column_then AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    AguaCheckerSourceData0000 checker_{name}_column_rest s r final).
Qed.
Print Assumptions checker_{name}_column_execution.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerLevelColumn.v').write_text(text)
    print('Generated both original level-column prelude refinements.')


if __name__ == '__main__':
    main()
