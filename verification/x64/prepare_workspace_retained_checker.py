#!/usr/bin/env python3
"""Retain original hoist state and the actual final frontier through preparation allocation."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);body=next(f[3]for f in functions if f[0]=='prepare_prelude')
 for _ in range(7):
  if body[0]!='seq':raise ValueError('original preparation prefix changed')
  body=body[2]
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontHighControlFrame AguaLFrontLowArrayFrame
 AguaLIwAlloc AguaLIwAllocFrame AguaLRuntimeSelectedReturn AguaLAllocationFrame AguaLPrepareHoistFrame
 AguaCheckerPrepareHoistFrame AguaCheckerPrepareWorkspace AguaCheckerSourceProgram AguaCheckerPreparePreludeHead AguaCheckerIwAlloc AguaCheckerHoistZero.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLFrontHighControlFrame AguaLFrontLowArrayFrame
 AguaLIwAlloc AguaLIwAllocFrame AguaLRuntimeSelectedReturn AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W iwAllocMemory checkerPrepareAfterZero.
Theorem checker_prepare_workspace_retained fuel s count signal final:
 locals s 1%nat=count->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterHead s=Ok(signal,final)->
 exists out used first allocated cleared,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[count]s=Ok([out],first)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[count](setLoc first 2 out)=Ok([used],allocated)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[used;count;W 0](setLoc allocated 3 used)=Ok([W 0],cleared)/\\
 out=readWord(heap s)(tier0 1)(W 200)/\\U used=U out+U count/\\
 U used+U count<wordModulus/\\U used+U count<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\\
 HighControlFrame(heap s)(heap first)/\\HighControlFrame(heap first)(heap allocated)/\\
 LowArrayFrame(heap allocated)(heap cleared)/\\
 (forall offset,U offset<U count->readWord(heap cleared)(tier0 200)(add used offset)=W 0)/\\
 (forall address,(U address<U used\\/U used+U count<=U address)->readWord(heap cleared)(tier0 200)address=readWord(heap s)(tier0 200)address)/\\
 AguaLPrepareHoistFrame.Frame(heap s)(heap cleared)/\\U(frontier(heap cleared))=U used+U count/\\
 List.length(words(heap cleared)(tier0 200))=List.length(words(heap s)(tier0 200))/\\
 locals cleared 0%nat=locals s 0%nat/\\locals cleared 1%nat=count/\\locals cleared 2%nat=out/\\locals cleared 3%nat=used/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterZero(setLoc cleared 4(W 0))=Ok(signal,final).
Proof.
 intros Count Run;rewrite checker_prepare_workspace_definition in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[2%nat]"iw_alloc"[Var 1] _ s [count] signal final ltac:(cbn[evalArgs evalE bind];rewrite Count;reflexivity) Run)
 as(values1 & first & Call1 & Tail1).
 destruct(checker_iw_alloc fuel s count values1 first Call1)
 as(out & Values1 & Out & First & Room1 & Small1 & Frontier1 & Frame1 & Workspace1).
 subst values1;cbn[setLocs]in Tail1.
 assert(Locals1:locals first=locals s)by(rewrite First;reflexivity).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[3%nat]"iw_alloc"[Var 1] _(setLoc first 2 out)[count] signal final ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals1,Count;reflexivity) Tail1)
 as(values2 & allocated & Call2 & Tail2).
 destruct(checker_iw_alloc fuel(setLoc first 2 out)count values2 allocated Call2)
 as(used & Values2 & Used & Allocated & Room2 & Small2 & Frontier2 & Frame2 & Workspace2).
 subst values2;cbn[setLocs]in Tail2.
 assert(Locals2:locals allocated=locals(setLoc first 2 out))by(rewrite Allocated;reflexivity).
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[4%nat]"hoist_zero"[Var 3;Var 1;Const(W 0)] _(setLoc allocated 3 used)[used;count;W 0] signal final
 ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite Locals2;cbn[setLoc locals];rewrite Locals1,Count;reflexivity) Tail2)
 as(values3 & cleared & Call3 & Tail3).
 cbn[heap setLoc]in Room2,Frame2,Workspace2,Used.
 assert(Adjacent:U used=U out+U count)by(rewrite Used;exact Frontier1).
 destruct(checker_hoist_zero fuel(setLoc allocated 3 used)used count values3 cleared Small2 ltac:(cbn[heap setLoc];rewrite Workspace2;exact Room2) Call3)
 as(Values3 & Frame3 & Zero & Outside & Sizes & Bytes).
 subst values3;cbn[setLocs]in Tail3.
 assert(Locals3:locals cleared=locals(setLoc allocated 3 used))by(eapply invoke_locals;exact Call3).
 assert(Protected:AguaLPrepareHoistFrame.Frame(heap s)(heap cleared)).
 {{ pose proof(checker_prepare_hoist_frame "iw_alloc" fuel[count]s[out]first checker_prepare_hoist_iw_alloc_member Call1)as A.
   pose proof(checker_prepare_hoist_frame "iw_alloc" fuel[count](setLoc first 2 out)[used]allocated checker_prepare_hoist_iw_alloc_member Call2)as B.
   pose proof(checker_prepare_hoist_frame "hoist_zero" fuel[used;count;W 0](setLoc allocated 3 used)[W 0]cleared checker_prepare_hoist_hoist_zero_member Call3)as C.
   cbn[heap setLoc]in B,C;exact(AguaLPrepareHoistFrame.trans _ _ _(AguaLPrepareHoistFrame.trans _ _ _ A B)C). }}
 assert(FinalFrontier:U(frontier(heap cleared))=U used+U count).
 {{ unfold frontier;rewrite(low_array_control _ _ Frame3);exact Frontier2. }}
 exists out,used,first,allocated,cleared.
 split;[exact Call1|split;[exact Call2|split;[exact Call3|split;[exact Out|split;[exact Adjacent|split;[exact Small2|]]]]]].
 split;[rewrite Workspace1 in Room2;exact Room2|split;[exact Frame1|split;[exact Frame2|split;[exact Frame3|split;[exact Zero|]]]]].
 split.
 - intros address Away;rewrite(Outside address Away);unfold readWord;cbn[heap setLoc];rewrite Workspace2,Workspace1;reflexivity.
 - split;[exact Protected|split;[exact FinalFrontier|split]].
   + rewrite(Sizes(tier0 200));cbn[heap setLoc];rewrite Workspace2,Workspace1;reflexivity.
   +
   rewrite Locals3;cbn[setLoc locals];rewrite Locals2;cbn[setLoc locals];rewrite Locals1,Count.
   exact(conj eq_refl(conj eq_refl(conj eq_refl(conj eq_refl Tail3)))).
Qed.
Print Assumptions checker_prepare_workspace_retained.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareWorkspaceRetained.v').write_text(text)
 print('Generated actual allocation/zeroing with retained hoist state and frontier; not compiled.')
if __name__=='__main__':main()
