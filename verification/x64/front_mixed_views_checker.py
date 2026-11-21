#!/usr/bin/env python3
"""Retain the name/universe extension evidence already derived by actual mixed source execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_apply_checker import HEADER
from front_mixed_name_source_checker import TEXT as NAME_TEXT
from front_mixed_level_source_checker import TEXT as LEVEL_TEXT
def retained(which,text):
 old='checker_apply_mixed_source_'+which
 assert text.count('Theorem '+old+' ')==1
 text=text.replace(old,old+'_views')
 tail="st_exprs st'=st_exprs st /\\st_decls st'=st_decls st."
 assert text.count(tail)==1
 graph='names'if which=='name'else'levels'
 relation='NameViewsExtend'if which=='name'else'LevelViewsExtend'
 text=text.replace(tail,f"{relation} {graph} {graph}' /\\"+tail)
 oldproof='conj Complete(conj Exprs Decls)'
 assert text.count(oldproof)==(2 if which=='name'else 1)
 text=text.replace(oldproof,'conj Complete(conj Views(conj Exprs Decls))')
 return HEADER+'''From ConLeche Require Import AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension.
Import AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension.
'''+text
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for which,text in [('name',NAME_TEXT),('level',LEVEL_TEXT)]:
  (a.output/('AguaCheckerFrontMixed'+which.capitalize()+'Views.v')).write_text(retained(which,text))
 print('Generated direct mixed source name/universe updates retaining proved graph extension.')
if __name__=='__main__':main()
