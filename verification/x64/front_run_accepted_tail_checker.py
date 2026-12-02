#!/usr/bin/env python3
"""Connect the original frontend's terminal return to source input extraction."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaLFrontRunCode AguaLFrontAllFileInput AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode
 AguaCheckerFrontRunAcceptedInput.
Import AguaLFrontRunCode AguaLFrontAllFileInput AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontAllFileRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLArenaMemory AguaLFrontInductiveWorkCode.
Theorem checker_front_run_accepted_tail input cursor fuel s final names levels lists graph persistent scratch handles nameHandles levelHandles raw rich:
 frontInput(heap s)=input->locals s 0=W(Z.of_nat cursor)->Z.of_nat cursor<wordModulus->
 U(locals s 3)<=Z.of_nat cursor->Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)+(List.length input-cursor)+4<=Datatypes.S fuel)%nat->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls raw)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(frontRunTail "front_line")s=Ok(Returned[W 0],final)->
 exists records,AllFileInputLines input cursor records/\(List.length records<=List.length input-cursor)%nat.
Proof.
 intros Input Cursor Fits Counter Size Enough Initial Utf8 Ready Arena Flag Small70 Small71 Run.
 change(bind(exec AguaCheckerSourceProgram(Datatypes.S fuel)(frontRunLoop "front_line")s)
 (fun result=>let '(signal,middle):=result in match signal with Normal=>Ok(Returned[W 0],middle)|_=>Ok(signal,middle)end)=Ok(Returned[W 0],final))in Run.
 destruct(exec AguaCheckerSourceProgram(Datatypes.S fuel)(frontRunLoop "front_line")s)as[[signal middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 assert(Accepted:signal=Normal\/signal=Returned[W 0]).
 { destruct signal as[| |values];[left;reflexivity|discriminate|right;injection Run as Values Final;subst values;reflexivity]. }
 exact(checker_front_run_accepted_input(List.length input-cursor)%nat input cursor(Datatypes.S fuel)s signal middle
 names levels lists graph persistent scratch handles nameHandles levelHandles raw rich
 eq_refl Input Cursor Fits Counter Size Enough Initial Utf8 Ready Arena Flag Small70 Small71 Loop Accepted).
Qed.
Print Assumptions checker_front_run_accepted_tail.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRunAcceptedTail.v').write_text(HEADER+TEXT)
 print('Generated actual frontend terminal-return/source-history join; not compiled.')
if __name__=='__main__':main()
