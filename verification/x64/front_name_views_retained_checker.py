#!/usr/bin/env python3
"""Retain name extensions through original retained frontend initialization and run."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_name_views_history_checker import once
from front_retained_init_arena_checker import TEXT as ARENA
from front_retained_init_ready_checker import TEXT as READY
from front_retained_run_checker import TEXT as RUN
from front_retained_fuel_checker import TEXT as FUEL
IMPORT='From ConLeche Require Import AguaLArenaNameGraphExtension.\nImport AguaLArenaNameGraphExtension.\n'

def arena_views():
 text=ARENA.replace('checker_front_retained_init_arena','checker_front_retained_init_arena_views')
 text=once(text,"exists names' levels' nv lv,\n", "exists names' levels' nv lv,NameViewsExtend names names'/\\\n")
 return once(text,"exists names',levels',nv,lv;split;[exact After|]", "exists names',levels',nv,lv;split;[exact Names|split;[exact After|]]")

def ready_views():
 text=READY.replace('checker_front_retained_init_ready','checker_front_retained_init_ready_views')
 text=text.replace('AguaCheckerFrontRetainedInitArena','AguaCheckerFrontRetainedInitArenaViews').replace('checker_front_retained_init_arena','checker_front_retained_init_arena_views')
 text=once(text,"exists names' levels' nv lv,\n", "exists names' levels' nv lv,NameViewsExtend names names'/\\\n")
 text=once(text,"as[Values[Locals[Bytes[ReadyAfter[names'[levels'[nv[lv[After ArenaAfter]]]]]]]]].", "as[Values[Locals[Bytes[ReadyAfter[names'[levels'[nv[lv[Views[After ArenaAfter]]]]]]]]]].")
 return once(text,"exists names',levels',nv,lv;split;[exact After|split].", "exists names',levels',nv,lv;split;[exact Views|split;[exact After|split]].")

def run_views():
 text=RUN.replace('checker_front_retained_run','checker_front_retained_run_views')
 text=text.replace('AguaCheckerFrontRetainedInitReady','AguaCheckerFrontRetainedInitReadyViews').replace('checker_front_retained_init_ready','checker_front_retained_init_ready_views')
 text=text.replace('AguaCheckerFrontAllFileRunTail','AguaCheckerFrontAllFileRunTailViews').replace('checker_front_run_all_file_tail','checker_front_run_all_file_tail_views')
 text=once(text,"Utf8State raw' rich'/\\", "Utf8State raw' rich'/\\NameViewsExtend names names'/\\")
 text=once(text,"as[InitReturn[InitLocals[Bytes[ReadyAfter[FlagAfter[Small70After[Small71After[initNames[initLevels[nv[lv[Initial[InitialUtf8 InitialArena]]]]]]]]]]]]].", "as[InitReturn[InitLocals[Bytes[ReadyAfter[FlagAfter[Small70After[Small71After[initNames[initLevels[nv[lv[InitViews[Initial[InitialUtf8 InitialArena]]]]]]]]]]]]]].")
 text=once(text,'Fold & Utf8Final & Last & ReadyFinal','Fold & Utf8Final & LoopViews & Last & ReadyFinal')
 return once(text,'split;[exact Fold|split;[exact Utf8Final|split;[exact Last|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]]].',
  'split;[exact Fold|split;[exact Utf8Final|split;[intros h node Read;exact(LoopViews h node(InitViews h node Read))|split;[exact Last|split;[exact ReadyFinal|split;[exact ArenaFinal|split;[exact FlagFinal|split;[exact Small70Final|split;[exact Small71Final|]]]]]]]]].')

def fuel_views():
 text=FUEL.replace('checker_front_retained_any_fuel','checker_front_retained_any_fuel_views')
 text=text.replace('AguaCheckerFrontRetainedRun','AguaCheckerFrontRetainedRunViews').replace('checker_front_retained_run','checker_front_retained_run_views')
 return once(text,"Utf8State raw' rich'/\\", "Utf8State raw' rich'/\\NameViewsExtend names names'/\\")

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerFrontRetainedInitArenaViews',arena_views()),('AguaCheckerFrontRetainedInitReadyViews',ready_views()),('AguaCheckerFrontRetainedRunViews',run_views()),('AguaCheckerFrontRetainedFuelViews',fuel_views())]:
  (a.output/(name+'.v')).write_text(IMPORT+text)
 print('Generated four retained frontend wrappers exposing name extension; not compiled.')
if __name__=='__main__':main()
