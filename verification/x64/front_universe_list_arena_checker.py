#!/usr/bin/env python3
"""Prove exact actual universe-list effects and physical graph/handle readback."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListCallObserved AguaCheckerSourceProgram AguaCheckerSourceData
 AguaCheckerStringRead AguaCheckerFrontUniverseListMatch AguaCheckerFrontUniverseListFind AguaCheckerFrontUniverseListPush AguaCheckerFrontUniverseListIntern.
Import ListNotations X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListCallObserved.
Open Scope string_scope.
Unset Implicit Arguments.
Definition universeListStorageCalls name:=String.eqb name "intern_ls"||String.eqb name "ls_push"||String.eqb name "ls_find"||
 String.eqb name "ls_match"||String.eqb name "lit_hash"||String.eqb name "limbs_eq".
Theorem checker_universe_list_store_program:ExtraStoreProgram 39 40 58(W 40)universeListStorageCalls AguaCheckerSourceProgram.
Proof.
 intros name fd Allowed Lookup;unfold universeListStorageCalls in Allowed;rewrite !orb_true_iff in Allowed.
 destruct Allowed as[[[[[Allowed|Allowed]|Allowed]|Allowed]|Allowed]|Allowed];apply String.eqb_eq in Allowed;subst name.
 - rewrite checker_intern_ls_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_ls_push_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_ls_find_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_ls_match_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_lit_hash_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
 - rewrite checker_limbs_eq_lookup in Lookup;injection Lookup as <-;vm_compute;reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_universe_list_storage_frame fuel name args s values final:universeListStorageCalls name=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 ExtraStoreFrame 39 40 58(W 40)(heap s)(heap final).
Proof.
 apply call_extra_store_frame with(calls:=universeListStorageCalls);
 [discriminate|discriminate|discriminate|exact checker_universe_list_store_program].
Qed.
Theorem checker_intern_ls_constructor_frame fuel s o l values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[o;l]s=Ok(values,final)->
 ExtraConstructorFrame CLevels 58(heap s)(heap final).
Proof.
 intro Run;destruct(checker_universe_list_storage_frame fuel "intern_ls"[o;l]s values final eq_refl Run)as[Arrays Controls Bytes Globals Sizes].
 constructor;[intros a E R S C;apply Arrays;assumption|exact Controls|apply Sizes].
Qed.
Theorem checker_intern_ls_arena graph fuel s o l values final:
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[o;l]s=Ok(values,final)->(U(hd(W 0)values)<hmodulus)%Z->
 ExtraConstructorFrame CLevels 58(heap s)(heap final) /\locals final=locals s /\
 exists graph' value,values=[value] /\UniverseListsObserved graph'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListViewsExtend graph graph' /\physicalUniverseListView(heap final)value=Some(poolWords(heap s)o l).
Proof.
 intros Store Run Fit;split;[eapply checker_intern_ls_constructor_frame;exact Run|].
 exact(universe_list_call_observed graph AguaCheckerSourceProgram fuel AguaCheckerSourceData0000 "intern_ls" "lit_hash" "ls_find" "ls_match" "limbs_eq" "ls_push"
 (W 0)(W 2147483648)s o l values final ltac:(split;reflexivity)Store checker_lit_hash_lookup checker_limbs_eq_lookup checker_ls_match_lookup
 checker_ls_find_lookup checker_ls_push_lookup checker_intern_ls_lookup Run Fit).
Qed.
Print Assumptions checker_universe_list_store_program.
Print Assumptions checker_intern_ls_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniverseListArena.v').write_text(TEXT)
 print('Generated exact universe-list callee-closed effects and physical graph readback.')
if __name__=='__main__':main()
