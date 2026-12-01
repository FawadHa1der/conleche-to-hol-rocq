#!/usr/bin/env python3
"""Preserve every full ordinary and inductive row through an actual name source update."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNatIds
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelLine AguaLFrontApplyRecChild
 AguaLFrontSourceLineResultPayload AguaLFrontSourceNameApplyArguments AguaLFrontSourceLevelApplyArguments
 AguaLFrontSourceNameLevelLines AguaCheckerSourceProgram AguaCheckerFrontApplyRec
 AguaCheckerFrontApplyStr AguaCheckerFrontNumberApply AguaCheckerFrontLevelApply Scan ScanTypes.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNatIds AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontLevelLine AguaLFrontApplyRecChild AguaLFrontSourceLineResultPayload AguaLFrontSourceNameApplyArguments
 AguaLFrontSourceLevelApplyArguments AguaLFrontSourceNameLevelLines ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.

From ConLeche Require Import AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontInitialParams
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed AguaCheckerFrontMixedNameViews AguaCheckerFrontMixedLevelViews AguaCheckerFrontDeclarationArrayFrame.
Import AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationMixed.
Theorem checker_apply_mixed_name_full_history names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(ScanTypes.LRName i record)tag index a b c->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\exists names' value st',
 applyLine st(sourceNameLine i record)=inr st'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles((i,value)::nameHandles)levelHandles st'/\
 st_exprs st'=st_exprs st/\st_decls st'=st_decls st/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls st').
Proof.
 intros Payload Size Before Ready Arena Run.
 destruct(checker_apply_mixed_source_name_views names levels lists graph persistent scratch fuel s i record tag index a b c returned final
 handles nameHandles levelHandles st Payload Size Before Run)
 as(Returned & Locals & names' & value & st' & Applied & After & Views & Exprs & Decls).
 destruct(checker_declaration_arrays_frame "apply_rec"(Datatypes.S fuel)[tag;index;a;b;c]s returned final checker_declaration_apply_rec_frame_member Run)as[Rows Params].
 split;[exact Returned|split;[exact Locals|exists names',value,st']].
 split;[exact Applied|split;[exact After|split;[exact Exprs|split;[exact Decls|split]]]].
 - exact(param_ready_array(heap s)(heap final)Params Ready).
 - rewrite Decls;exact(full_declaration_mixed_arena names names' levels levels lists lists graph graph persistent persistent scratch scratch
   (heap s)(heap final)handles handles nameHandles ((i,value)::nameHandles) levelHandles levelHandles st st'(st_decls st)
   Before After Views(fun _ _ _ H=>H)(fun _ _ H=>H)(fun _ _ H=>H)Rows Params Ready Arena).
Qed.
Print Assumptions checker_apply_mixed_name_full_history.
'''

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("output",type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyMixedNameFullHistory.v').write_text(TEXT)
 print("Generated actual name full declaration history preservation.")
if __name__=="__main__":main()
