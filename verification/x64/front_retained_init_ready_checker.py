#!/usr/bin/env python3
"""Prove original frontend execution with retained physical graphs and declaration prefix."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontPreludePrefix AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode
 AguaLFrontWorkSmallCalls AguaCheckerSourceProgram AguaCheckerFrontRetainedInitArena AguaCheckerFrontControlFlag.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontPreludePrefix AguaLFrontResetState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.

Theorem checker_front_retained_init_ready names levels lists graph persistent scratch st rich fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState st)->
 Utf8State st rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_init"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\(forall array,AguaL.bytes(heap final)array=AguaL.bytes(heap s)array)/\
 ParamReady(heap final)/\readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 exists names' levels' nv lv,
 TenSourceState names' levels' lists graph persistent scratch(heap final)[][(0%nat,nv)][(0%nat,lv)](resetSourceDeclarations(st_decls st))/\
 Utf8State(resetSourceDeclarations(st_decls st))(resetSourceDeclarations(st_decls rich))/\
 FullDeclarationArena levels'(heap final)(st_decls(resetSourceDeclarations(st_decls st))).
Proof.
 intros Before Utf8 Ready Arena Flag Small70 Small71 Run.
 destruct(checker_front_retained_init_arena names levels lists graph persistent scratch st fuel s values final Before Ready Arena Run)
 as[Values[Locals[Bytes[ReadyAfter[names'[levels'[nv[lv[After ArenaAfter]]]]]]]]].
 split;[exact Values|split;[exact Locals|split;[exact Bytes|split;[exact ReadyAfter|split]]]].
 - rewrite(checker_front_control_flag "front_init" fuel[]s values final checker_front_init_control_member Run);exact Flag.
 - split;[eapply work_small_call;[exact Run|exact Small70]|split;[eapply work_small_call;[exact Run|exact Small71]|]].
   exists names',levels',nv,lv;split;[exact After|split].
   + unfold resetSourceDeclarations;apply prepend_utf8;[exact utf8_state_init|exact(utf8_decls _ _ Utf8)].
   + rewrite reset_source_declarations;exact ArenaAfter.
Qed.
Print Assumptions checker_front_retained_init_ready.

'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontRetainedInitReady.v').write_text(TEXT)
 print('Generated original retained frontend execution theorem.')
if __name__=='__main__':main()
