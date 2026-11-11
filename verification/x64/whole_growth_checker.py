#!/usr/bin/env python3
"""Check all original constructor whole growth branches against proved source code."""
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
    text='''(** Complete original growth execution for all nineteen constructor tables,
     from incoming physical layout through the exact independent growth model. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapExec AguaLArenaFindRenaming
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaGrowHash
  AguaLArenaGrowComplete AguaLArenaGrowOriginalModel AguaLArenaGrowCompleteMap
  AguaCheckerSourceProgram AguaCheckerGrowClear.
Import X64Words AguaL AguaLMapSource AguaLMapExec AguaLArenaFindRenaming AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaRelation AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaGrowOriginalModel AguaLArenaGrowCompleteMap.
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
        text+=fr'''Theorem checker_{name}_whole_growth_definition : checker_{name}_growth_source=mapS (lvF {shift}) (growCode {array} {mode}).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_whole_growth_execution fuel s r t :
  TierLayout (constructorSchema {constructor}) (heap s) (locals s 0) ->
  exec AguaCheckerSourceProgram fuel checker_{name}_growth_source s=Ok (r,t) ->
  r=Normal /\ growModel {array} {mode} (locals s 0) (heap s)=Some (heap t) /\
  GrowFrame (pullLocals (lvF {shift}) s) (pullLocals (lvF {shift}) t).
Proof.
  intros Layout Run; rewrite checker_{name}_whole_growth_definition in Run.
  exact (mapped_grow_complete AguaCheckerSourceProgram fuel (lvF {shift}) (constructorSchema {constructor}) {mode} s r t
    (lv_injective {shift}) (constructor_schema_wf {constructor}) Layout Run).
Qed.
Print Assumptions checker_{name}_whole_growth_execution.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerWholeGrowth.v').write_text(text)
    print('Generated nineteen full original complete growth execution refinements.')

if __name__=='__main__':main()
