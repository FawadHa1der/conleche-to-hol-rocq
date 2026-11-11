#!/usr/bin/env python3
"""Check all original constructor marked-range reinsertion tails against proved source code."""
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
    text='''(** The complete two-range marked-entry reinsertion tail of all nineteen
     original growth branches, with actual abort budgets and displacement chains. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapExec AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaRehashStep AguaLArenaRehashRanges AguaLArenaRehashMap
  AguaCheckerSourceProgram AguaCheckerGrowClear.
Import X64Words AguaL AguaLMapSource AguaLMapExec AguaLArenaFindRenaming AguaLArenaGrowHash
  AguaLArenaRehashStep AguaLArenaRehashRanges AguaLArenaRehashMap.
Open Scope Z_scope.
Unset Implicit Arguments.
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
        text+=fr'''Definition checker_{name}_rehash_source := checker_growth_tail 4 checker_{name}_growth_source.
Theorem checker_{name}_rehash_definition : checker_{name}_rehash_source=mapS (lvF {shift}) (rangesCode {array} {mode}).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_rehash_execution fuel s r t :
  exec AguaCheckerSourceProgram fuel checker_{name}_rehash_source s=Ok (r,t) ->
  r=Normal /\ rangesAt {array} {mode} (pullLocals (lvF {shift}) s)=Some (heap t) /\
  RehashFrame (pullLocals (lvF {shift}) s) (pullLocals (lvF {shift}) t).
Proof.
  intro Run; rewrite checker_{name}_rehash_definition in Run.
  exact (mapped_ranges_success AguaCheckerSourceProgram fuel (lvF {shift}) {array} {mode} s r t
    (lv_injective {shift}) Run).
Qed.
Print Assumptions checker_{name}_rehash_execution.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerRehash.v').write_text(text)
    print('Generated nineteen full original marked-range reinsertion execution refinements.')

if __name__=='__main__':main()
