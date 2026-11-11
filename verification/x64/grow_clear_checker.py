#!/usr/bin/env python3
"""Identify the actual nineteen growth prefixes and prove their clearing effects.

Selection paths are untrusted syntax processing; each exact equality is checked
against the already audited literal source program by Rocq computation.
"""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program

ROOT = Path(__file__).resolve().parents[2]
SOURCE_SHA = '80d245634197fc34ed64228ed34f90619e3df50cd3133399542fff8a8a80c789'
INSTANCES = [('app_push','CApp'),('bvar_push','CBVar'),('const_push','CConst'),
    ('forall_push','CForall'),('fvar_push','CFVar'),('imax_push','CIMax'),('lam_push','CLam'),
    ('letE_push','CLet'),('lit_push','CLit'),('ls_push','CLevels'),('max_push','CMax'),
    ('nanon_push','CAnon'),('nnum_push','CNum'),('nstr_push','CStr'),('param_push','CParam'),
    ('proj_push','CProj'),('sort_push','CSort'),('succ_push','CSucc'),('zero_push','CZero')]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    _,functions=read_program(source)
    indices={f[0]:i for i,f in enumerate(functions)}
    parts=' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({indices[n]//32 for n,_ in INSTANCES}))
    text=f'''(** The actual growth branches pass through their proved clear-prefix state.
     This does not yet claim preservation through the later sweep/reinsertion. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLMapSource AguaLMapExec AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaFindRenaming AguaLArenaGrowHeadCode AguaLArenaGrowZeroCode
  AguaLArenaGrowClear AguaLArenaGrowClearThen AguaCheckerSourceProgram {parts}.
Import AguaL AguaLMapSource AguaLMapExec AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaFindRenaming AguaLArenaGrowHeadCode AguaLArenaGrowZeroCode AguaLArenaGrowClear AguaLArenaGrowClearThen.
Unset Implicit Arguments.
Fixpoint checker_growth_tail n c := match n,c with
| O,_=>c | Datatypes.S k,Seq _ d=>checker_growth_tail k d | _,_=>Skip end.
Definition checker_growth_branch c := match c with Seq (Ite _ growth _) _=>growth | _=>Skip end.
Definition checker_growth_remainder c := match c with Seq _ (Seq _ rest)=>rest | _=>Skip end.
'''
    for name,constructor in INSTANCES:
        index=indices[name]
        current=functions[index][3];position=0;found=[]
        while isinstance(current,list) and current[0]=='seq':
            item=current[1]
            if isinstance(item,list) and item[0]=='if':
                branch=item[2]
                if isinstance(branch,list) and branch[0]=='seq' and branch[2][0]=='seq' and branch[2][1][0]=='while':
                    head1=branch[1][1]
                    first=head1[1]
                    if first[0]=='set' and first[2][0:2]==['b','add'] and first[2][2][0]=='l64t':
                        found.append((position,int(first[2][2][1]),int(first[1])-2))
            current=current[2];position+=1
        if len(found)!=1:raise ValueError(f'expected one growth prefix in {name}: {found}')
        position,array,shift=found[0]
        text+=fr'''Definition checker_{name}_growth_source := checker_growth_branch
  (checker_growth_tail {position} (body AguaCheckerSourceFn{index:04d})).
Definition checker_{name}_growth_remainder := checker_growth_remainder checker_{name}_growth_source.
Theorem checker_{name}_growth_clear_definition : checker_{name}_growth_source=
  Seq (mapS (lvF {shift}) (growHead {array}))
    (Seq (mapS (lvF {shift}) (growZeroLoop {array})) checker_{name}_growth_remainder).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_growth_clear_execution fuel s r t :
  TierLayout (constructorSchema {constructor}) (heap s) (locals s 0) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) checker_{name}_growth_source s=Ok (r,t) ->
  exists mid,ClearPost (constructorSchema {constructor}) (pullLocals (lvF {shift}) s) (pullLocals (lvF {shift}) mid) /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) checker_{name}_growth_remainder mid=Ok (r,t).
Proof.
  intros Layout Run; rewrite checker_{name}_growth_clear_definition in Run.
  exact (mapped_grow_clear_then AguaCheckerSourceProgram fuel (lvF {shift}) (constructorSchema {constructor})
    checker_{name}_growth_remainder s r t (lv_injective {shift}) Layout Run).
Qed.
Print Assumptions checker_{name}_growth_clear_execution.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerGrowClear.v').write_text(text)
    print('Generated nineteen exact actual growth-prefix clearing refinements.')

if __name__=='__main__':main()
