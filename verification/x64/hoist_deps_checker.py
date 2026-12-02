#!/usr/bin/env python3
"""Bind the original declaration dispatcher and derive its actual empty seen state."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_deps_of')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistExprFrame
 AguaLHoistExecutionState AguaLHoistSeenMeaning AguaLHoistDepsCode AguaLHoistDepsStart
 AguaCheckerHoistMemoClear AguaCheckerHoistSeenFrame AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistExecutionState AguaLHoistDepsCode AguaLHoistDepsStart.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_deps_definition:AguaCheckerSourceFn{index:04d}=exactDeps "hs_clear" "hoist_walk" "hoist_block_go".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_deps_lookup:lookup AguaCheckerSourceProgram "hoist_deps_of"=Some(exactDeps "hs_clear" "hoist_walk" "hoist_block_go").
Proof. rewrite <-checker_hoist_deps_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
 text+=r'''Theorem checker_hoist_deps_ready graph nameTable fuel current index row target stack count s values final table seen:
 Ready graph nameTable table seen(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps_of"[current;index;row;target;stack;count]s=Ok(values,final)->
 exists remaining returned after signal last,
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram remaining)(dispatchBody "hoist_walk" "hoist_block_go")
 (taggedState returned after)=Ok(signal,last)/\
 values=retVal signal/\heap final=heap last/\locals final=locals s/\
 Ready graph nameTable(fun _=>None)[](heap after)/\HoistFrame(heap s)(heap after)/\
 locals(taggedState returned after)2=row/\
 locals(taggedState returned after)7=readWord(heap(taggedState returned after))(tier0 67)(locals(taggedState returned after)2).
Proof.
 intros State Call.
 destruct(AguaLHoistDepsStart.execution AguaCheckerSourceProgram fuel "hoist_deps_of" "hs_clear" "hoist_walk" "hoist_block_go"
 current index row target stack count s values final checker_hoist_deps_lookup Call)
 as[remaining[returned[after[signal[last[Fuel[Clear[Branch[Values[Memory Locals]]]]]]]]]].
 destruct(checker_hs_clear_source remaining(entryState current index row target stack count s)returned after table(proj1 State)Clear)
 as[Returned[AfterLocals[Seen Frame]]].
 pose proof(checker_hoist_seen_name_memo "hs_clear" remaining[](entryState current index row target stack count s)returned after nameTable
 checker_hoist_seen_hs_clear_member(proj1(proj2(proj2 State)))Clear)as Names.
 pose proof(AguaLHoistExprFrame.observed graph _ _ Frame(proj2(proj2(proj2 State))))as Graph.
 exists remaining,returned,after,signal,last;split;[exact Branch|split;[exact Values|split;[exact Memory|split;[exact Locals|split]]]].
 - exact(conj Seen(conj AguaLHoistSeenMeaning.empty(conj Names Graph))).
 - split;[exact Frame|split].
   + cbn[taggedState setLoc locals Nat.eqb];rewrite AfterLocals;reflexivity.
   + reflexivity.
Qed.
Print Assumptions checker_hoist_deps_ready.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistDeps.v').write_text(text)
 print('Generated literal declaration dispatcher and its actual memo-clear initialization.')
if __name__=='__main__':main()
