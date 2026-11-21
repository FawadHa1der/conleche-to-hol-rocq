#!/usr/bin/env python3
"""Carry complete declaration lifetime through the original whole mixed source-line drivers."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
from front_whole_mixed_names_checker import theorem as named_theorem
from front_whole_ten_source_checker import TEXT as TEN_TEXT
EXTRA=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontWholeTenSource AguaCheckerByteFrame
 AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontParamPutRoom AguaLFrontDeclArena
 AguaCheckerFrontApplyMixedNameHistory AguaCheckerFrontApplyMixedLevelHistory AguaCheckerFrontApplyTenHistory.
Import AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontParamPutRoom AguaLFrontDeclArena.
'''
def replace_once(text,before,after):
 assert text.count(before)==1,(before,text.count(before))
 return text.replace(before,after)
def named(which):
 text=named_theorem(which).replace('checker_front_line_mixed_'+which,'checker_front_line_mixed_'+which+'_history')
 text=text.replace('checker_apply_mixed_source_'+which,'checker_apply_mixed_'+which+'_history')
 text=replace_once(text,'levelHandles st->\n invoke','levelHandles st->\n ParamReady(heap s)->DeclarationArena levels(heap s)(st_decls st)->\n invoke')
 text=replace_once(text,'Initial Run.','Initial Ready Arena Run.')
 text=replace_once(text,'Initial Applied)','Initial Ready Arena Applied)')
 text=replace_once(text,'AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.','AguaL.bytes(heap final)243=AguaL.bytes(heap s)243 /\\\n ParamReady(heap final)/\\DeclarationArena '+('levels'if which=='name'else"levels'")+"(heap final)(st_decls st').")
 text=replace_once(text,'After & Exprs & Decls).','After & Exprs & Decls & ReadyFinal & ArenaFinal).')
 text=replace_once(text,'conj Exprs(conj Decls Input)','conj Exprs(conj Decls(conj Input(conj ReadyFinal ArenaFinal)))')
 return HEADER+EXTRA+text
def ten():
 text=TEN_TEXT[TEN_TEXT.index('Theorem checker_front_line_ten_source'):]
 text=text.replace('checker_front_line_ten_source','checker_front_line_ten_history').replace('checker_apply_ten_source','checker_apply_ten_history')
 text=replace_once(text,'levelHandles st->\n invoke','levelHandles st->\n ParamReady(heap s)->DeclarationArena levels(heap s)(st_decls st)->\n invoke')
 text=replace_once(text,'Initial Run.','Initial Ready Arena Run.')
 text=replace_once(text,'Payload Initial Size Applied)','Payload Initial Ready Arena Size Applied)')
 text=replace_once(text,'AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.','AguaL.bytes(heap final)243=AguaL.bytes(heap s)243 /\\\n ParamReady(heap final)/\\DeclarationArena levels(heap final)(st_decls st\').')
 text=replace_once(text,'After & Names & Levels & Decls).','After & Names & Levels & Decls & ReadyFinal & ArenaFinal).')
 text=replace_once(text,'conj Names(conj Levels(conj Decls Input))','conj Names(conj Levels(conj Decls(conj Input(conj ReadyFinal ArenaFinal))))')
 return HEADER+EXTRA+'''From ConLeche Require Import AguaLFrontSourceExprDispatch AguaLFrontNatSpanLineResultPayload.
Import AguaLFrontSourceExprDispatch AguaLFrontNatSpanLineResultPayload.
'''+text
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for which in ['name','level']:(a.output/('AguaCheckerFrontWholeMixed'+which.capitalize()+'History.v')).write_text(named(which))
 (a.output/'AguaCheckerFrontWholeTenHistory.v').write_text(ten())
 print('Generated whole actual name/universe/all-ten source lines with complete prior declaration retention.')
if __name__=='__main__':main()
