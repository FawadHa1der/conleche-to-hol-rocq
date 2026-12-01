#!/usr/bin/env python3
"""Connect the actual reserved empty-list call to complete retained frontend state."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax AguaLArenaUniverseListPoolBounded
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExtraProtectedMemory
 AguaLFrontUniverseListStateFrame AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLReservedListState
 AguaLRomNamePins AguaLRomNamesPins AguaCheckerSourceProgram AguaCheckerFrontUniverseListArena AguaCheckerFrontConstantLists.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax AguaLArenaUniverseListPoolBounded
 AguaLArenaNameLevelState AguaLArenaExtraConstructorFrame AguaLArenaExtraProtectedMemory
 AguaLFrontUniverseListStateFrame AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLReservedListState
 AguaLRomNamePins AguaLRomNamesPins.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_reserved_list_state fuel names levels lists graph persistent scratch s values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[W 0;W 0]s=Ok(values,final)->
 U(hd(W 0)values)<4294967296->
 exists lists' value,values=[value]/\UniverseListViewsExtend lists lists'/\
 TenSourceState names levels lists' graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 (forall nf lf,denoteMemoryUniverseList levels(heap final)nf lf value=Some[])/\
 (forall index name,NamePinAt(heap s)index name->NamePinAt(heap final)index name).
Proof.
 intros Before Run Fit.
 pose proof(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before)as Eight.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _ Eight)as Lists.
 destruct(checker_intern_ls_arena lists fuel s(W 0)(W 0)values final Lists Run Fit)
 as(Frame & Locals & lists' & value & Values & Observed & ListsAfter & Views & Physical).
 pose proof(checker_universe_list_storage_frame fuel "intern_ls"[W 0;W 0]s values final eq_refl Run)as Storage.
 pose proof(universe_list_storage_pool(heap s)(heap final)Storage(eight_pool _ _ _ _ _ _ _ _ _ Eight))as PoolAfter.
 assert(BoundsAfter:UniverseListPoolBounded(heap final)).
 { apply(checker_intern_ls_bounded lists fuel s(W 0)(W 0)values final Lists(eight_list_bound _ _ _ _ _ _ _ _ _ Eight));[|exact Run].
   change(0+0<=U(poolTop(heap s)));pose proof(U_range(poolTop(heap s)));lia. }
 pose proof(reserved_list_ten_state names levels lists lists' graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles st
 Before Frame PoolAfter BoundsAfter ListsAfter Views)as After.
 exists lists',value;split;[exact Values|split;[exact Views|split;[exact After|split]]].
 - intros nf lf;unfold denoteMemoryUniverseList;rewrite Physical;reflexivity.
 - intros index name Meaning;exact(name_pins_read_frame names names levels levels(heap s)(heap final)
   (eight_shared _ _ _ _ _ _ _ _ _ Eight)(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After))
   (fun _ _ Old=>Old)ltac:(apply(extra_arrays _ _ _ _ Frame);discriminate)index name Meaning).
Qed.
Print Assumptions checker_reserved_list_state.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedListState.v').write_text(TEXT)
 print('Generated actual reserved empty-list interning and full state retention.')
if __name__=='__main__':main()
