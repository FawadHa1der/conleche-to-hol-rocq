#!/usr/bin/env python3
"""Retain the complete frontend through the original reserved zero interner."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState
 AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaZeroStoresSyntax
 AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaHandle AguaLArenaSchemas
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelMeaning AguaLFrontNullaryFrames AguaLFrontNullaryPool
 AguaLFrontNameTableFrame AguaLFrontLevelTableExtension AguaLFrontNameConstructorFrame AguaLFrontNullaryConstructorFrames
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaLRomNamePins AguaLRomNamesPins
 AguaCheckerSourceProgram AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaNameGraph AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaZeroStoresSyntax AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaHandle AguaLArenaSchemas
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontLevelMeaning AguaLFrontNullaryFrames AguaLFrontNullaryPool
 AguaLFrontNameTableFrame AguaLFrontLevelTableExtension AguaLFrontNameConstructorFrame AguaLFrontNullaryConstructorFrames
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaLRomNamePins AguaLRomNamesPins.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_zero_state names levels lists graph persistent scratch fuel s returned final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_zero"[]s=Ok(returned,final)->
 locals final=locals s/\exists value levels',returned=[value]/\LevelViewsExtend levels levels'/\
 TenSourceState names levels' lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontLevelMeaning levels'(heap final)value Syntax.LZero/\
 ConstructorFrame CZero(heap s)(heap final)/\
 (forall index name,NamePinAt(heap s)index name->NamePinAt(heap final)index name).
Proof.
 intros Before Run.
 pose proof Before as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(zero_stores_syntax names 0 levels AguaCheckerSourceProgram fuel "intern_zero" "zero_find" "zero_push"
 checker_zero_push_growth s returned final(state_names _ _ _ Shared)(state_constructed _ _ _ Shared)(state_levels _ _ _ Shared)
 checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run)
 as(Locals & NamesAfter & value & levels' & Values & Views & BuiltAfter & LevelsAfter & Meaning & Metadata).
 assert(After:NameLevelState names levels'(heap final))by(constructor;assumption).
 destruct(front_zero_tables_frame names levels AguaCheckerSourceProgram fuel "intern_zero" "zero_find" "zero_push"
 checker_zero_push_growth s returned final Shared checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run)as[NameFrame LevelFrame].
 destruct(front_zero_pool names levels AguaCheckerSourceProgram fuel "intern_zero" "zero_find" "zero_push"
 checker_zero_push_growth s returned final Shared Pool NameBounds checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run)as[PoolAfter BoundsAfter].
 pose proof(front_zero_frame names levels AguaCheckerSourceProgram fuel "intern_zero" "zero_find" "zero_push"
 checker_zero_push_growth s returned final Shared checker_zero_find_lookup checker_zero_push_lookup checker_intern_zero_lookup Run)as Frame.
 split;[exact Locals|exists value,levels';split;[exact Values|split;[exact Views|split]]].
 - eapply mixed_source_state.
   + exact Before.
   + apply nonexpr_plain_call;[exact Pool|apply(name_constructor_nonexpr CZero);[right;reflexivity|exact Frame]].
   + intros h node Old;exact Old.
   + exact Views.
   + exact After.
   + exact BoundsAfter.
   + exact(front_name_table_frame names names(heap s)(heap final)nameHandles(st_names st)(state_names _ _ _ Shared)NamesAfter(fun _ _ Old=>Old)NameFrame Names).
   + exact(front_level_table_extend names names levels levels'(heap s)(heap final)levelHandles(st_levels st)(state_names _ _ _ Shared)NamesAfter
     (fun _ _ Old=>Old)Views LevelsAfter LevelFrame Levels).
   + reflexivity.
 - split;[exists 0%nat,1%nat;exact Meaning|split;[exact Frame|]].
   intros index name Old;exact(name_pins_read_frame names names levels levels'(heap s)(heap final)Shared After(fun _ _ H=>H)
   ltac:(apply(frame_arrays _ _ _ _ _ Frame);discriminate)index name Old).
Qed.
Print Assumptions checker_reserved_zero_state.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedZeroState.v').write_text(TEXT)
 print('Generated original zero interning with full frontend and name pin retention.')
if __name__=='__main__':main()
