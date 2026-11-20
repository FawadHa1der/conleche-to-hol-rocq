#!/usr/bin/env python3
"""Bind actual node_const to parsed name/list payloads and bounded hydrated children."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''(** Actual node_const computes both children from the original parsed
    name ID and list pointer before calling the real constant interner. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaHandle AguaLArenaMemoLayout
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaUniverseListGraph
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternBounded
 AguaLArenaUniverseListSyntax AguaLFrontLevelTable AguaLFrontNameTable AguaLFrontNameMeaning AguaLFrontNatIds
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontNodeConstAccepted
 AguaLFrontUniversePutModel AguaLFrontUniversePutSlice AguaLFrontUniversePutState AguaLFrontConstantPrefixFrame
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerFrontUniversePut AguaCheckerFrontUniversePointer AguaCheckerFrontUniverseListArena
 AguaCheckerFrontUniverseListIntern AguaCheckerFrontUniverseListPush AguaCheckerFrontUniverseListFind AguaCheckerFrontUniverseListMatch AguaCheckerStringRead
 AguaCheckerFrontExpressionChildren AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemoLayout
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaUniverseListGraph
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternBounded
 AguaLArenaUniverseListSyntax AguaLFrontLevelTable AguaLFrontNameTable AguaLFrontNameMeaning AguaLFrontNatIds
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontNodeConstAccepted
 AguaLFrontUniversePutModel AguaLFrontUniversePutSlice AguaLFrontUniversePutState AguaLFrontConstantPrefixFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W universePutModel.
Theorem checker_intern_ls_bounded graph fuel s offset length values final:
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 UniverseListPoolBounded(heap s)->U offset+U length<=U(poolTop(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 UniverseListPoolBounded(heap final).
Proof.
 intros Store Bounds Slice Run.
 exact(universe_list_intern_bounded AguaCheckerSourceProgram fuel AguaCheckerSourceData0000 "intern_ls" "lit_hash" "ls_find" "ls_match" "limbs_eq" "ls_push"
 (W 0)(W 2147483648)s offset length(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)values final
 Store Bounds Slice checker_lit_hash_lookup checker_limbs_eq_lookup checker_ls_match_lookup checker_ls_find_lookup checker_ls_push_lookup checker_intern_ls_lookup Run).
Qed.
Theorem checker_ls_put_intern_bounded names levels graph fuel s start ids offset count sp values final handles levelValues:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->FrontLevelTable levels(heap s)handles levelValues->
 UniverseListPoolBounded(heap s)->UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->ListPointer(heap s)start ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_put"[start]s=Ok([offset;count],sp)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;count]sp=Ok(values,final)->
 UniverseListPoolBounded(heap final).
Proof.
 intros Pool Bounds State Table ListBounds Lists Size Pointer Put Intern.
 destruct(checker_ls_put_pointer names levels graph fuel s start ids[offset;count]sp handles levelValues
 Pool Bounds State Table ListBounds Lists Size Pointer Put)as[LP[PoolP[StateP[BoundsP[TableP[ListBoundsP[ListsP Meaning]]]]]]].
 apply(checker_intern_ls_bounded graph fuel sp offset count values final ListsP ListBoundsP);[|exact Intern].
 pose proof(universe_put_slice_bounded fuel(heap s)start offset count(heap sp)Pool(proj2(checker_ls_put_execution fuel s start _ sp Put)))as Slice;lia.
Qed.
Theorem checker_node_const_lists names levels graph fuel s a b nameId ids values final nameHandles nameValues handles levelValues:
 PoolOK(heap s)->NamePoolBounded(heap s)->NameLevelState names levels(heap s)->FrontNameTable(heap s)nameHandles nameValues->
 FrontLevelTable levels(heap s)handles levelValues->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->NaturalValue a nameId->ListPointer(heap s)b ids->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"node_const"[a;b]s=Ok(values,final)->
 exists sl nameHandle listHandle returned name us graph' nf lf,
 locals sl=locals s /\ConstantPrefixFrame(heap s)(heap sl) /\
 U nameHandle<4294967296 /\U listHandle<4294967296 /\
 PoolOK(heap sl) /\NameLevelState names levels(heap sl) /\NamePoolBounded(heap sl) /\
 FrontLevelTable levels(heap sl)handles levelValues /\UniverseListPoolBounded(heap sl) /\
 UniverseListColumns(heap sl)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListsObserved graph'(heap sl) /\UniverseListViewsExtend graph graph' /\
 table_get nameValues nameId=Some name /\FrontNameMeaning(heap sl)nameHandle name /\
 table_get_list levelValues ids=Some us /\denoteMemoryUniverseList levels(heap sl)nf lf listHandle=Some us /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_const"[nameHandle;listHandle]sl=Ok(returned,final) /\
 values=[hd(W 0)returned].
Proof.
 intros Pool Bounds State Names Table ListBounds Lists Size Natural Pointer Run.
 destruct(node_const_accepted AguaCheckerSourceProgram fuel "node_const" "name_get" "ls_put" "intern_ls" "intern_const"
 64(W 70)(MemoSchema 72(W 64))"nsp_find"s a b values final checker_node_const_lookup checker_name_get_lookup checker_nsp_find_lookup Run)
 as(Allowed & nv & pv & sp & lv & sl & returned & Name & Put & Intern & Fit & Constant & Values).
 destruct(front_name_table_get AguaCheckerSourceProgram fuel "name_get" "nsp_find"s a[nv]s nameHandles nameValues
 checker_name_get_lookup checker_nsp_find_lookup Names Name)as[_[nh[name[NH[NFit[NameGet NameMeaning]]]]]].
 injection NH as NH;subst nh;change(table_get nameValues(Z.to_nat(U a))=Some name)in NameGet;rewrite(Natural Allowed)in NameGet.
 destruct(checker_ls_put_pointer names levels graph fuel s b ids pv sp handles levelValues
 Pool Bounds State Table ListBounds Lists Size Pointer Put)as(_ & _ & _ & _ & _ & _ & _ & count & us0 & nf0 & lf0 & PV & Rest).
 subst pv;cbn[hd tl]in Intern.
 pose proof(checker_ls_put_intern_bounded names levels graph fuel s b ids(poolTop(heap s))count sp lv sl handles levelValues
 Pool Bounds State Table ListBounds Lists Size Pointer Put Intern)as Bounded.
 destruct(checker_ls_put_intern_pointer names levels graph fuel s b ids(poolTop(heap s))count sp lv sl handles levelValues
 Pool Bounds State Table ListBounds Lists Size Pointer Put Intern Fit)as[Local[PoolL[StateL[BoundsL[TableL
 [graph'[value[us[nf[lf[LV[Offset[Length[Store[Observed[Extend[Get Meaning]]]]]]]]]]]]]]]]].
 assert(PrefixFrame:ConstantPrefixFrame(heap s)(heap sl)).
 { destruct(checker_ls_put_storage fuel s b[poolTop(heap s);count]sp Pool Put)as(_ & Write & _ & Prefix & _).
   exists(heap sp);split;[exact Write|split;[exact Prefix|split]].
   - exact(universe_put_top_monotone fuel(heap s)b _ _(Pool)(proj2(checker_ls_put_execution fuel s b _ sp Put))).
   - exact(checker_intern_ls_constructor_frame fuel sp(poolTop(heap s))count lv sl Intern). }
 subst lv;cbn[hd]in Fit,Constant.
 exists sl,nv,value,returned,name,us,graph',nf,lf;split;[exact Local|split;[exact PrefixFrame|]].
 split;[exact NFit|split;[exact Fit|split;[exact PoolL|split;[exact StateL|split;[exact BoundsL|split;[exact TableL|split;[exact Bounded|split;[exact Store|split;[exact Observed|split;[exact Extend|split;[exact NameGet|split]]]]]]]]]]].
 - exact(front_name_meaning_extend names names _ _ nv name(state_names _ _ _ State)(state_names _ _ _ StateL)(fun _ _ H=>H)NameMeaning).
 - exact(conj Get(conj Meaning(conj Constant Values))).
Qed.
Print Assumptions checker_intern_ls_bounded.
Print Assumptions checker_ls_put_intern_bounded.
Print Assumptions checker_node_const_lists.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontConstantLists.v').write_text(TEXT)
 print('Generated actual constant child hydration with complete CLevels bounds.')
if __name__=='__main__':main()
