#!/usr/bin/env python3
"""Retain existing NameViewsExtend evidence through complete name-line history."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from front_apply_mixed_name_full_history_checker import TEXT as APPLY
from front_whole_name_full_history_checker import TEXT as WHOLE
from front_whole_mixed_full_arena_checker import TEXT as MIXED
from front_line_source_arena_checker import HEADER

def once(text, old, new):
 if text.count(old)!=1:raise ValueError(('expected one source fragment',old,text.count(old)))
 return text.replace(old,new)

def apply_views():
 text=APPLY.replace('checker_apply_mixed_name_full_history','checker_apply_mixed_name_full_history_views')
 text=once(text,"st_exprs st'=st_exprs st/\\st_decls st'=st_decls st/\\", "NameViewsExtend names names'/\\st_exprs st'=st_exprs st/\\st_decls st'=st_decls st/\\")
 return once(text,'split;[exact Applied|split;[exact After|split;[exact Exprs|split;[exact Decls|split]]]].',
  'split;[exact Applied|split;[exact After|split;[exact Views|split;[exact Exprs|split;[exact Decls|split]]]]].')

def whole_views():
 text=WHOLE.replace('checker_front_line_mixed_name_full_history','checker_front_line_mixed_name_full_history_views')
 text=text.replace('AguaCheckerFrontApplyMixedNameFullHistory','AguaCheckerFrontApplyMixedNameFullHistoryViews').replace('checker_apply_mixed_name_full_history','checker_apply_mixed_name_full_history_views')
 text=once(text,"st_exprs st'=st_exprs st /\\st_decls st'=st_decls st /\\", "NameViewsExtend names names' /\\st_exprs st'=st_exprs st /\\st_decls st'=st_decls st /\\")
 text=once(text,'Source & After & Exprs & Decls & ReadyFinal','Source & After & Views & Exprs & Decls & ReadyFinal')
 return once(text,"exists names',value,st';exact(conj Source(conj After(conj Exprs(conj Decls(conj Input(conj ReadyFinal ArenaFinal)))))).",
  "exists names',value,st';exact(conj Source(conj After(conj Views(conj Exprs(conj Decls(conj Input(conj ReadyFinal ArenaFinal))))))).")

def mixed_views():
 text=MIXED.replace('checker_front_line_mixed_full_arena','checker_front_line_mixed_full_arena_views')
 text=text.replace('AguaCheckerFrontWholeMixedNameFullHistory','AguaCheckerFrontWholeMixedNameFullHistoryViews').replace('checker_front_line_mixed_name_full_history','checker_front_line_mixed_name_full_history_views')
 text=once(text,"applyLine st(mixedFrontendLine record)=inr st'/\\", "applyLine st(mixedFrontendLine record)=inr st'/\\NameViewsExtend names names'/\\")
 text=once(text,"names' & value & st' & Applied & After & Exprs", "names' & value & st' & Applied & After & Views & Exprs")
 common='exact(conj Applied(conj After(conj Decls(conj Bytes(conj ReadyFinal ArenaFinal))))).'
 if text.count(common)!=3:raise ValueError('mixed branches changed')
 text=text.replace(common,'exact(conj Applied(conj Views(conj After(conj Decls(conj Bytes(conj ReadyFinal ArenaFinal)))))).',1)
 text=text.replace(common,'exact(conj Applied(conj (fun _ _ H=>H)(conj After(conj Decls(conj Bytes(conj ReadyFinal ArenaFinal)))))).')
 text=once(text,'split;[reflexivity|split;[exact Initial|split;[reflexivity|split;[reflexivity|exact(conj Ready Arena)]]]].',
  'split;[reflexivity|split;[intros h node Read;exact Read|split;[exact Initial|split;[reflexivity|split;[reflexivity|exact(conj Ready Arena)]]]]].')
 return HEADER+text

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerFrontApplyMixedNameFullHistoryViews',apply_views()),('AguaCheckerFrontWholeMixedNameFullHistoryViews',whole_views()),('AguaCheckerFrontWholeMixedFullArenaViews',mixed_views())]:
  (a.output/(name+'.v')).write_text(text)
 print('Generated three strengthened existing name-history wrappers; not compiled.')
if __name__=='__main__':main()
