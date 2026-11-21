#!/usr/bin/env python3
"""Keep all earlier physical declarations across actual name and universe source updates."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_apply_checker import HEADER
EXTRA=r'''
From ConLeche Require Import AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontInitialParams
 AguaLFrontDeclArena AguaLFrontDeclMixedArena AguaCheckerFrontMixedNameViews AguaCheckerFrontMixedLevelViews AguaCheckerFrontDeclarationArrayFrame.
Import AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontDeclArena AguaLFrontDeclMixedArena.
'''
def theorem(which):
 cap=which.capitalize();graph='names'if which=='name'else'levels'
 state="names' levels"if which=='name'else"names levels'"
 handles="handles((i,value)::nameHandles)levelHandles"if which=='name'else"handles nameHandles((i,value)::levelHandles)"
 return f'''Theorem checker_apply_mixed_{which}_history names levels lists graph persistent scratch fuel s i record tag index a b c returned final handles nameHandles levelHandles st:
 LineOutputWords(heap s)(ScanTypes.LR{cap} i record)tag index a b c->
 {'Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->'if which=='name'else''}
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->DeclarationArena levels(heap s)(st_decls st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_rec"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0]/\\locals final=locals s/\\exists {graph}' value st',
 applyLine st(source{cap}Line i record)=inr st'/\\
 TenSourceState {state} lists graph persistent scratch(heap final){handles} st'/\\
 st_exprs st'=st_exprs st/\\st_decls st'=st_decls st/\\
 ParamReady(heap final)/\\DeclarationArena {'levels'if which=='name'else"levels'"}(heap final)(st_decls st').
Proof.
 intros Payload {'Size 'if which=='name'else''}Before Ready Arena Run.
 destruct(checker_apply_mixed_source_{which}_views names levels lists graph persistent scratch fuel s i record tag index a b c returned final
 handles nameHandles levelHandles st Payload {'Size 'if which=='name'else''}Before Run)
 as(Returned & Locals & {graph}' & value & st' & Applied & After & Views & Exprs & Decls).
 destruct(checker_declaration_arrays_frame "apply_rec"(Datatypes.S fuel)[tag;index;a;b;c]s returned final checker_declaration_apply_rec_frame_member Run)as[Rows Params].
 split;[exact Returned|split;[exact Locals|exists {graph}',value,st']].
 split;[exact Applied|split;[exact After|split;[exact Exprs|split;[exact Decls|split]]]].
 - exact(param_ready_array(heap s)(heap final)Params Ready).
 - rewrite Decls;exact(declaration_mixed_arena names {"names'"if which=='name'else'names'} levels {"levels'"if which=='level'else'levels'} lists lists graph graph persistent persistent scratch scratch
   (heap s)(heap final)handles handles nameHandles {"((i,value)::nameHandles)"if which=='name'else'nameHandles'} levelHandles {"((i,value)::levelHandles)"if which=='level'else'levelHandles'} st st'(st_decls st)
   Before After {"Views(fun _ _ _ H=>H)"if which=='name'else"(fun _ _ H=>H)Views"}(fun _ _ H=>H)(fun _ _ H=>H)Rows Params Arena).
Qed.
Print Assumptions checker_apply_mixed_{which}_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for which in ['name','level']:(a.output/('AguaCheckerFrontApplyMixed'+which.capitalize()+'History.v')).write_text(HEADER+EXTRA+theorem(which))
 print('Generated actual mixed name/universe application preserving all prior declarations.')
if __name__=='__main__':main()
