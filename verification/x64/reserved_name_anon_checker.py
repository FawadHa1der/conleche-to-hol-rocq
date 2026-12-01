#!/usr/bin/env python3
"""Retain the complete frontend through the actual anonymous-name interner."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelCalls
 AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax AguaLArenaNullaryInvokeFrame AguaLArenaHandle AguaLArenaSchemas
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNullaryFrames AguaLFrontNullaryPool
 AguaLFrontNameTableFrame AguaLFrontLevelTableFrame AguaLFrontNameConstructorFrame
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame
 AguaCheckerSourceProgram AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelCalls AguaLArenaNameGraph AguaLArenaNameGraphExtension
 AguaLArenaNameMemorySyntax AguaLArenaNullaryInvokeFrame AguaLArenaHandle AguaLArenaSchemas
 AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNullaryFrames AguaLFrontNullaryPool
 AguaLFrontNameTableFrame AguaLFrontLevelTableFrame AguaLFrontNameConstructorFrame
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontMixedSourceState AguaLFrontNonExprCallFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_reserved_name_anon names levels lists graph persistent scratch fuel s returned final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nanon"[]s=Ok(returned,final)->
 locals final=locals s/\exists value names',returned=[value]/\NameViewsExtend names names'/\
 TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 FrontNameMeaning(heap final)value Syntax.NAnon.
Proof.
 intros Before Run.
 pose proof Before as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 destruct(anon_shared_state levels names AguaCheckerSourceProgram fuel "intern_nanon" "nanon_find" "nanon_push"
 checker_nanon_push_growth s returned final Shared checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run)
 as[Locals[value[Values[names'[Views[After[Meaning Retained]]]]]]].
 destruct(front_anon_tables_frame names levels AguaCheckerSourceProgram fuel "intern_nanon" "nanon_find" "nanon_push"
 checker_nanon_push_growth s returned final Shared checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run)as[NameFrame LevelFrame].
 destruct(front_anon_pool names levels AguaCheckerSourceProgram fuel "intern_nanon" "nanon_find" "nanon_push"
 checker_nanon_push_growth s returned final Shared Pool NameBounds checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run)as[PoolAfter BoundsAfter].
 destruct(state_names _ _ _ Shared)as[ObservedNames[AnonStore Rest]].
 destruct(nullary_invoke_frame unit word NameKind CAnon tt AguaCheckerSourceProgram fuel "intern_nanon" "nanon_find" "nanon_push"
 checker_nanon_push_growth s(nameScratchOpen names)(anonRows(persistentNames names))(anonRows(scratchNames names))returned final
 ltac:(intros [];reflexivity)eq_refl AnonStore checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run)
 as[_[other[Other Frame]]].
 split;[exact Locals|exists value,names';split;[exact Values|split;[exact Views|split]]].
 - eapply mixed_source_state.
   + exact Before.
   + apply nonexpr_plain_call;[exact Pool|apply(name_constructor_nonexpr CAnon);[left;reflexivity|exact Frame]].
   + exact Views.
   + intros h levelValue datum Read;exact Read.
   + exact After.
   + exact BoundsAfter.
   + exact(front_name_table_frame names names'(heap s)(heap final)nameHandles(st_names st)(state_names _ _ _ Shared)(state_names _ _ _ After)Views NameFrame Names).
   + exact(front_level_table_names_frame names names' levels(heap s)(heap final)levelHandles(st_levels st)(state_names _ _ _ Shared)(state_names _ _ _ After)Views(state_levels _ _ _ After)LevelFrame Levels).
   + reflexivity.
 - exists 1%nat;eapply name_memory_syntax_complete;[exact(state_names _ _ _ After)|exact Meaning|reflexivity].
Qed.
Print Assumptions checker_reserved_name_anon.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNameAnon.v').write_text(TEXT)
 print('Generated original anonymous-name whole-frontend preservation.')
if __name__=='__main__':main()
