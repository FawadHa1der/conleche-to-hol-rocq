#!/usr/bin/env python3
"""Connect exact parsed list pointers to real pool hydration and interned readback."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaHandle AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaExtraConstructorFrame AguaLArenaSchemas
 AguaLFrontLevelTable AguaLFrontSourceConstantPayload AguaLFrontUniversePutModel AguaLFrontUniversePointerMeaning
 AguaLFrontUniversePutState AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListMemoryFrame
 AguaLFrontUniverseListStateFrame AguaLFrontUniverseListMeaningFrame
 AguaCheckerSourceProgram AguaCheckerFrontUniversePut AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaExtraConstructorFrame AguaLArenaSchemas
 AguaLFrontLevelTable AguaLFrontSourceConstantPayload AguaLFrontUniversePutModel AguaLFrontUniversePointerMeaning
 AguaLFrontUniversePutState AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListMemoryFrame
 AguaLFrontUniverseListStateFrame AguaLFrontUniverseListMeaningFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W universePutModel.
Theorem checker_ls_put_pointer names levels graph fuel s start ids values final handles levelValues:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->FrontLevelTable levels(heap s)handles levelValues->
 UniverseListPoolBounded(heap s)->UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->ListPointer(heap s)start ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_put"[start]s=Ok(values,final)->
 locals final=locals s /\PoolOK(heap final) /\NameLevelState names levels(heap final) /\NamePoolBounded(heap final) /\
 FrontLevelTable levels(heap final)handles levelValues /\UniverseListPoolBounded(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph) /\
 exists count us nf lf,values=[poolTop(heap s);count] /\U count=Z.of_nat(List.length ids) /\
 table_get_list levelValues ids=Some us /\
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName(heap final)nf)levels lf)(poolWords(heap final)(poolTop(heap s))count)=Some us.
Proof.
 intros Pool Bounds State Table ListBounds Lists Size Pointer Run.
 destruct(checker_ls_put_execution fuel s start values final Run)as[Locals Model].
 destruct(checker_ls_put_storage fuel s start values final Pool Run)as[_[Frame[Pool'[Prefix Rest]]]].
 destruct(universe_put_pointer_meaning names levels fuel(heap s)start ids values(heap final)handles levelValues
 Pool Bounds State Table Size Pointer Model)as[State'[Bounds'[Table' Meaning]]].
 split;[exact Locals|split;[exact Pool'|split;[exact State'|split;[exact Bounds'|split;[exact Table'|split]]]]].
 - exact(universe_list_pool_bounded_frame _ _ Frame(universe_put_top_monotone _ _ _ _ _ Pool Model)ListBounds).
 - split;[exact(universe_list_columns_pool_frame _ _ _ _ _ Frame Prefix ListBounds Lists)|exact Meaning].
Qed.
Theorem checker_ls_put_intern_pointer names levels graph fuel s start ids offset count sp values final handles levelValues:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->FrontLevelTable levels(heap s)handles levelValues->
 UniverseListPoolBounded(heap s)->UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->ListPointer(heap s)start ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_put"[start]s=Ok([offset;count],sp)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;count]sp=Ok(values,final)->
 U(hd(W 0)values)<hmodulus->
 locals final=locals s /\PoolOK(heap final) /\NameLevelState names levels(heap final) /\NamePoolBounded(heap final) /\
 FrontLevelTable levels(heap final)handles levelValues /\
 exists graph' value us nf lf,values=[value] /\offset=poolTop(heap s) /\U count=Z.of_nat(List.length ids) /\
 UniverseListColumns(heap final)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListsObserved graph'(heap final) /\UniverseListViewsExtend graph graph' /\
 table_get_list levelValues ids=Some us /\denoteMemoryUniverseList levels(heap final)nf lf value=Some us.
Proof.
 intros Pool Bounds State Table ListBounds Lists Size Pointer Put Intern Fit.
 destruct(checker_ls_put_pointer names levels graph fuel s start ids[offset;count]sp handles levelValues
 Pool Bounds State Table ListBounds Lists Size Pointer Put)as[LP[PoolP[StateP[BoundsP[TableP[ListBoundsP[ListsP
 [count'[us[nf[lf[Values[Length[Get Meaning]]]]]]]]]]]]]].
 injection Values as Offset Count;subst count';rewrite <-Offset in Meaning.
 destruct(checker_intern_ls_arena graph fuel sp offset count values final ListsP Intern Fit)
 as[Frame[LI[graph'[value[Returned[Observed[Lists'[Extend View]]]]]]]].
 split;[now rewrite LI,LP|split].
 - exact(universe_list_storage_pool _ _(checker_universe_list_storage_frame fuel "intern_ls"[offset;count]sp values final eq_refl Intern)PoolP).
 - split;[eapply universe_list_extra_name_level_state;eassumption|split].
   + exact(universe_list_extra_name_bounded _ _ Frame BoundsP).
   + split;[eapply universe_list_level_table_frame;eassumption|].
     exists graph',value,us,nf,lf;split;[exact Returned|split;[exact Offset|split;[exact Length|split;[exact Lists'|split;[exact Observed|split;[exact Extend|split;[exact Get|]]]]]]].
     exact(universe_list_intern_meaning names levels _ _ value _ us nf lf StateP Frame View Meaning).
Qed.
Print Assumptions checker_ls_put_pointer.
Print Assumptions checker_ls_put_intern_pointer.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniversePointer.v').write_text(TEXT)
 print('Generated actual source-pointer, pool and list-interner semantic composition.')
if __name__=='__main__':main()
