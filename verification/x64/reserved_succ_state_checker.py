#!/usr/bin/env python3
"""Retain complete frontend and pin meanings through actual reserved successor interning."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
 AguaLArenaSchema AguaLArenaSchemas AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLFrontLevelMeaning AguaLFrontSuccTables AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaLRomNamePins AguaLRomNamesPins AguaCheckerSourceProgram AguaCheckerKeyedFind AguaCheckerLevelColumnPush AguaCheckerLevelGraph AguaCheckerLevelIntern
 AguaCheckerFrontSuccNonExprFrame AguaCheckerFrontNamePoolBounds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
 AguaLArenaSchema AguaLArenaSchemas AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLFrontLevelMeaning AguaLFrontSuccTables AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaLRomNamePins AguaLRomNamesPins.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_succ_state names levels lists graph persistent scratch fuel s key child returned final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 FrontLevelMeaning levels(heap s)key child->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_succ"[key]s=Ok(returned,final)->
 locals final=locals s/\exists value levels',returned=[value]/\LevelViewsExtend levels levels'/\
 TenSourceState names levels' lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontLevelMeaning levels'(heap final)value(Syntax.LSucc child)/\
 ExtraConstructorFrame CSucc 55(heap s)(heap final)/\
 (forall index name,NamePinAt(heap s)index name->NamePinAt(heap final)index name).
Proof.
 intros Before Child Run.
 pose proof Before as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof checker_succ_push_complete_lookup as Push;rewrite checker_arena_tag_table_exact in Push.
 destruct(front_succ_tables names levels child AguaCheckerSourceProgram fuel "intern_succ" "succ_find" "succ_push"
 (W 67108864)(W 2214592512)s key returned final nameHandles(st_names st)levelHandles(st_levels st)
 Shared Child Names Levels ltac:(split;reflexivity)checker_succ_find_keyed_lookup Push checker_intern_succ_complete_lookup Run)
 as(Locals & value & levels' & Values & Views & After & NamesAfter & LevelsAfter & Meaning).
 assert(Frame:ExtraConstructorFrame CSucc 55(heap s)(heap final)).
 { pose proof(@call_extra_store_frame 6 7 55(W 6)succExpressionFrameCalls AguaCheckerSourceProgram fuel "intern_succ"[key]s returned final
 ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)checker_succ_expression_store_program eq_refl Run)
 as[Arrays Controls Bytes Globals Sizes].
 constructor;[intros a E R S C;apply Arrays;assumption|exact Controls|apply Sizes]. }
 split;[exact Locals|exists value,levels';split;[exact Values|split;[exact Views|split]]].
 - exact(mixed_source_state names names levels levels' lists graph persistent scratch(heap s)(heap final)handles nameHandles nameHandles levelHandles levelHandles st st
 Before(nonexpr_plain_call _ _ Pool(checker_succ_nonexpr_frame fuel[key]s returned final Run))(fun _ _ Old=>Old)Views After
 (checker_succ_name_pool_bound fuel[key]s returned final Run NameBounds)NamesAfter LevelsAfter eq_refl).
 - split;[exact Meaning|split;[exact Frame|]].
   intros index name Old;exact(name_pins_read_frame names names levels levels'(heap s)(heap final)Shared After(fun _ _ H=>H)
   ltac:(apply(extra_arrays _ _ _ _ Frame);discriminate)index name Old).
Qed.
Print Assumptions checker_reserved_succ_state.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedSuccState.v').write_text(TEXT)
 print('Generated actual successor call with full frontend and reserved pin retention.')
if __name__=='__main__':main()
