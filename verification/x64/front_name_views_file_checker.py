#!/usr/bin/env python3
"""Retain name-view extension through rich lines and the actual complete file loop."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
from front_name_views_history_checker import once
from front_whole_mixed_rich_full_arena_checker import TEXT as RICH
from front_whole_all_file_checker import TEXT as ALL
from front_all_file_run_loop_checker import TEXT as LOOP
from front_all_file_run_tail_checker import TEXT as TAIL

def rich_views():
 text=RICH.replace('checker_front_line_mixed_rich_full_arena','checker_front_line_mixed_rich_full_arena_views')
 text=text.replace('AguaCheckerFrontWholeMixedFullArena','AguaCheckerFrontWholeMixedFullArenaViews').replace('checker_front_line_mixed_full_arena','checker_front_line_mixed_full_arena_views')
 text=once(text,"Utf8State raw' rich'/\\", "Utf8State raw' rich'/\\NameViewsExtend names names'/\\")
 text=once(text,"raw' & Applied & After & Decls", "raw' & Applied & Views & After & Decls")
 return once(text,'exact(conj Rich(conj Utf8Final(conj After(conj Input(conj ReadyFinal ArenaFinal))))).',
  'exact(conj Rich(conj Utf8Final(conj Views(conj After(conj Input(conj ReadyFinal ArenaFinal)))))).')

def all_views():
 text=ALL.replace('checker_front_line_all_file','checker_front_line_all_file_views')
 text=text.replace('AguaCheckerFrontWholeMixedRichFullArena','AguaCheckerFrontWholeMixedRichFullArenaViews').replace('checker_front_line_mixed_rich_full_arena','checker_front_line_mixed_rich_full_arena_views')
 text=once(text,"Utf8State raw' rich'/\\", "Utf8State raw' rich'/\\NameViewsExtend names names'/\\")
 text=once(text,'split;[reflexivity|split;[exact Utf8|split;[exact Initial|split;[reflexivity|exact(conj Ready Arena)]]]].',
  'split;[reflexivity|split;[exact Utf8|split;[intros h node Read;exact Read|split;[exact Initial|split;[reflexivity|exact(conj Ready Arena)]]]]].')
 old='exact(conj Applied(conj Utf8Final(conj After(conj Input(conj ReadyFinal ArenaFinal))))).'
 if text.count(old)!=2:raise ValueError('ordinary and inductive branch proofs changed')
 return text.replace(old,'exact(conj Applied(conj Utf8Final(conj (fun _ _ H=>H)(conj After(conj Input(conj ReadyFinal ArenaFinal)))))).')

def loop_views():
 text=LOOP.replace('checker_front_run_all_file_loop','checker_front_run_all_file_loop_views')
 text=text.replace('AguaCheckerFrontWholeAllFile','AguaCheckerFrontWholeAllFileViews').replace('checker_front_line_all_file','checker_front_line_all_file_views')
 text=once(text,"Utf8State raw' rich'/\\", "Utf8State raw' rich'/\\NameViewsExtend names names'/\\")
 old='Applied & Utf8After & After & Bytes'
 if text.count(old)!=2:raise ValueError('two line call destructs changed')
 text=text.replace(old,'Applied & Utf8After & Views & After & Bytes')
 text=once(text,'split;[reflexivity|split;[exact Utf8|split;[exact Initial|split;[exact Ready|split;[exact Arena|exact(conj Flag(conj Small70(conj Small71 eq_refl)))]]]]].',
  'split;[reflexivity|split;[exact Utf8|split;[intros h node Read;exact Read|split;[exact Initial|split;[exact Ready|split;[exact Arena|exact(conj Flag(conj Small70(conj Small71 eq_refl)))]]]]]].')
 text=once(text,'exact(conj Utf8After(conj After(conj ReadyAfter(conj ArenaAfter(conj FlagAfter(conj Small70After(conj Small71After Bytes))))))).',
  'exact(conj Utf8After(conj Views(conj After(conj ReadyAfter(conj ArenaAfter(conj FlagAfter(conj Small70After(conj Small71After Bytes)))))))).')
 text=once(text,'Fold & Utf8Final & FinalState & ReadyFinal','Fold & Utf8Final & FinalViews & FinalState & ReadyFinal')
 text=once(text,'split;[exact Utf8Final|split;[exact FinalState|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]].',
  'split;[exact Utf8Final|split;[intros h node Read;exact(FinalViews h node(Views h node Read))|split;[exact FinalState|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]]].')
 return text

def tail_views():
 text=TAIL.replace('checker_front_run_all_file_tail','checker_front_run_all_file_tail_views')
 text=text.replace('AguaCheckerFrontAllFileRunLoop','AguaCheckerFrontAllFileRunLoopViews').replace('checker_front_run_all_file_loop','checker_front_run_all_file_loop_views')
 return once(text,"Utf8State raw' rich'/\\", "Utf8State raw' rich'/\\NameViewsExtend names names'/\\")

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerFrontWholeMixedRichFullArenaViews',rich_views()),('AguaCheckerFrontWholeAllFileViews',all_views()),('AguaCheckerFrontAllFileRunLoopViews',loop_views()),('AguaCheckerFrontAllFileRunTailViews',tail_views())]:
  (a.output/(name+'.v')).write_text(HEADER+text)
 print('Generated four strengthened actual rich-line and file-loop wrappers; not compiled.')
if __name__=='__main__':main()
