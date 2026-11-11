#!/usr/bin/env python3
"""Check all original constructor top-down growth sweeps against proved source code."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import INSTANCES, ROOT, SOURCE_SHA


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    _,functions=read_program(source);bodies={f[0]:f[3] for f in functions}
    exact0={'CZero','CAnon'};exact1={'CBVar','CParam','CSort','CSucc'}
    exact2={'CApp','CConst','CFVar','CForall','CIMax','CLam','CMax'}
    text='''(** Complete original top-down sweep execution for all nineteen tables.
     The later marked-entry reinsertion and global table invariant remain separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapExec AguaLArenaFindRenaming
  AguaLArenaGrowMarks AguaLArenaGrowHash AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep
  AguaLArenaGrowSweepLoop AguaLArenaGrowSweepMap AguaCheckerSourceProgram AguaCheckerGrowClear.
Import X64Words AguaL AguaLMapSource AguaLMapExec AguaLArenaFindRenaming AguaLArenaGrowMarks
  AguaLArenaGrowHash AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep AguaLArenaGrowSweepLoop AguaLArenaGrowSweepMap.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checker_growth_sweep c := match checker_growth_tail 3 c with Seq loop _=>loop | _=>Skip end.
'''
    for name,constructor in INSTANCES:
        current=bodies[name];found=[]
        while isinstance(current,list) and current[0]=='seq':
            item=current[1]
            if isinstance(item,list) and item[0]=='if':
                branch=item[2]
                if isinstance(branch,list) and branch[0]=='seq' and branch[2][0]=='seq' and branch[2][1][0]=='while':
                    first=branch[1][1][1]
                    if first[0]=='set' and first[2][0:2]==['b','add'] and first[2][2][0]=='l64t':
                        found.append((int(first[2][2][1]),int(first[1])-2))
            current=current[2]
        if len(found)!=1:raise ValueError(f'expected one growth in {name}')
        array,shift=found[0]
        mode='ExactZero' if constructor in exact0 else 'ExactWord' if constructor in exact1 else 'ExactPair' if constructor in exact2 else 'Fingerprint'
        text+=fr'''Definition checker_{name}_sweep_source := checker_growth_sweep checker_{name}_growth_source.
Theorem checker_{name}_sweep_definition : checker_{name}_sweep_source=mapS (lvF {shift}) (sweepLoop {array} {mode}).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_sweep_execution fuel s r t : 0<U (locals s {shift+1}) ->
  exec AguaCheckerSourceProgram fuel checker_{name}_sweep_source s=Ok (r,t) ->
  r=Normal /\ (heap t,rangesOf (pullLocals (lvF {shift}) t))=sweepAt {array} {mode} (pullLocals (lvF {shift}) s) /\
  locals t {shift+3}=W 0 /\ SweepFrame (pullLocals (lvF {shift}) s) (pullLocals (lvF {shift}) t).
Proof.
  intros Positive Run; rewrite checker_{name}_sweep_definition in Run.
  exact (mapped_sweep_success AguaCheckerSourceProgram fuel (lvF {shift}) {array} {mode} s r t
    (lv_injective {shift}) Positive Run).
Qed.
Print Assumptions checker_{name}_sweep_execution.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerGrowSweep.v').write_text(text)
    print('Generated nineteen full original growth-sweep execution refinements.')

if __name__=='__main__':main()
