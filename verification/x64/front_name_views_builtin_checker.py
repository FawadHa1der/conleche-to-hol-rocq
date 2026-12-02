#!/usr/bin/env python3
"""Retain frontend name-view evidence across builtin prelude and user execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_name_views_history_checker import once
from front_name_views_retained_checker import IMPORT
from prelude_retained_frontend_checker import TEXT as PRELUDE
from builtin_prelude_source_checker import TEXT as BUILTIN
from builtin_user_frontend_checker import TEXT as USER

def prelude_views():
 text=PRELUDE.replace('checker_prelude_retained_frontend','checker_prelude_retained_frontend_views')
 text=text.replace('AguaCheckerFrontRetainedFuel','AguaCheckerFrontRetainedFuelViews').replace('checker_front_retained_any_fuel','checker_front_retained_any_fuel_views')
 text=once(text,'Utf8State raw SourcePreludeParse.state/\\',"Utf8State raw SourcePreludeParse.state/\\NameViewsExtend names names'/\\")
 old="as[Returned[Locals[names'[levels'[lists'[graph'[persistent'[scratch'[handles'[nameHandles'[levelHandles'[raw[rich[Fold[Utf8[After[ReadyAfter[ArenaAfter[FlagAfter[Small70After[Small71After Bytes]]]]]]]]]]]]]]]]]]]]]."
 new="as[Returned[Locals[names'[levels'[lists'[graph'[persistent'[scratch'[handles'[nameHandles'[levelHandles'[raw[rich[Fold[Utf8[Views[After[ReadyAfter[ArenaAfter[FlagAfter[Small70After[Small71After Bytes]]]]]]]]]]]]]]]]]]]]]]."
 text=once(text,old,new)
 return once(text,'split;[exact Utf8|split].','split;[exact Utf8|split;[exact Views|split]].')

def builtin_views():
 text=BUILTIN.replace('checker_builtin_prelude_source','checker_builtin_prelude_source_views')
 text=text.replace('AguaCheckerPreludeRetainedFrontend','AguaCheckerPreludeRetainedFrontendViews').replace('checker_prelude_retained_frontend','checker_prelude_retained_frontend_views')
 text=once(text,'Utf8State raw SourcePreludeParse.state/\\',"Utf8State raw SourcePreludeParse.state/\\NameViewsExtend names names'/\\")
 text=once(text,'raw & Utf8 & After & ReadyAfter','raw & Utf8 & Views & After & ReadyAfter')
 return once(text,'split;[exact Utf8|split;[rewrite Final;exact ResetSource|split;[rewrite Final;exact ResetReady|split;[rewrite Final;exact ResetArena|split]]]].',
  'split;[exact Utf8|split;[exact Views|split;[rewrite Final;exact ResetSource|split;[rewrite Final;exact ResetReady|split;[rewrite Final;exact ResetArena|split]]]]].')

def user_views():
 text=USER.replace('checker_builtin_user_frontend','checker_builtin_user_frontend_views')
 text=text.replace('AguaCheckerBuiltinPreludeSource','AguaCheckerBuiltinPreludeSourceViews').replace('checker_builtin_prelude_source','checker_builtin_prelude_source_views')
 text=text.replace('AguaCheckerFrontRetainedFuel','AguaCheckerFrontRetainedFuelViews').replace('checker_front_retained_any_fuel','checker_front_retained_any_fuel_views')
 text=once(text,'Utf8State raw(prependDeclarations(st_decls SourcePreludeParse.state)user)/\\',"Utf8State raw(prependDeclarations(st_decls SourcePreludeParse.state)user)/\\NameViewsExtend names names'/\\")
 text=once(text,'praw & PUtf8 & PState & PReady','praw & PUtf8 & PViews & PState & PReady')
 old="as[Values[Locals[names'[levels'[lists'[graph'[persistent'[scratch'[handles'[nameHandles'[levelHandles'[raw[rich[Fold[Utf8[After[ReadyAfter[ArenaAfter[FlagAfter[Small70After[Small71After Bytes]]]]]]]]]]]]]]]]]]]]]."
 new="as[Values[Locals[names'[levels'[lists'[graph'[persistent'[scratch'[handles'[nameHandles'[levelHandles'[raw[rich[Fold[Utf8[Views[After[ReadyAfter[ArenaAfter[FlagAfter[Small70After[Small71After Bytes]]]]]]]]]]]]]]]]]]]]]]."
 text=once(text,old,new)
 return once(text,'split;[reflexivity|split;[exact Utf8|split;[exact After|split;[exact ReadyAfter|split;[exact ArenaAfter|split;[exact FlagAfter|split;[exact Small70After|split;[exact Small71After|]]]]]]]].',
  'split;[reflexivity|split;[exact Utf8|split;[intros h node Read;exact(Views h node(PViews h node Read))|split;[exact After|split;[exact ReadyAfter|split;[exact ArenaAfter|split;[exact FlagAfter|split;[exact Small70After|split;[exact Small71After|]]]]]]]]].')

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True)
 for name,text in [('AguaCheckerPreludeRetainedFrontendViews',prelude_views()),('AguaCheckerBuiltinPreludeSourceViews',builtin_views()),('AguaCheckerBuiltinUserFrontendViews',user_views())]:
  (a.output/(name+'.v')).write_text(IMPORT+text)
 print('Generated three builtin/user frontend name-extension wrappers; not compiled.')
if __name__=='__main__':main()
