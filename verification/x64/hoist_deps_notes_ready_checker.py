#!/usr/bin/env python3
"""Retain exact visited-only initialization and caller arguments before declaration notes."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistExprFrame
 AguaLHoistExecutionState AguaLHoistSeenMeaning AguaLHoistSeenOnly AguaLHoistDepsCode AguaLHoistDepsStart
 AguaCheckerHoistDeps AguaCheckerHoistMemoClear AguaCheckerHoistSeenFrame AguaCheckerHoistSeenOnly AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistSeenOnly AguaLHoistExecutionState AguaLHoistDepsCode AguaLHoistDepsStart.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_deps_notes_ready graph nameTable fuel current index row target stack count s values final table seen:
 Ready graph nameTable table seen(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps_of"[current;index;row;target;stack;count]s=Ok(values,final)->
 exists remaining returned after signal last,
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram remaining)(dispatchBody "hoist_walk" "hoist_block_go")
 (taggedState returned after)=Ok(signal,last)/\
 values=retVal signal/\heap final=heap last/\locals final=locals s/\
 Ready graph nameTable(fun _=>None)[](heap after)/\HoistFrame(heap s)(heap after)/\SeenOnly(heap s)(heap after)/\
 (forall i,(i<6)%nat->locals(taggedState returned after)i=localsInit[current;index;row;target;stack;count]i)/\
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
 pose proof(proj2(checker_seen_only_frame "hs_clear" remaining[](entryState current index row target stack count s)returned after
 checker_seen_only_hs_clear_member Clear))as Only.
 exists remaining,returned,after,signal,last;split;[exact Branch|split;[exact Values|split;[exact Memory|split;[exact Locals|split]]]].
 - exact(conj Seen(conj AguaLHoistSeenMeaning.empty(conj Names Graph))).
 - split;[exact Frame|split;[exact Only|split;[|reflexivity]]].
   intros i Bound;do 6(destruct i as[|i];[cbn[taggedState setLoc locals Nat.eqb];rewrite AfterLocals;reflexivity|]);lia.
Qed.
Print Assumptions checker_hoist_deps_notes_ready.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistDepsNotesReady.v').write_text(TEXT)
 print('Generated exact visited-only clear and shared caller arguments before actual declaration notes.')
if __name__=='__main__':main()
