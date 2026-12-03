(** Actual checker intern_ls and str_ls1 return physically readable list
    handles. The bound previously required by the arena theorem is derived
    from the actual execution, rather than supplied as an output premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExtraConstructorFrame
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLFrontUniverseListStoreFrame
 AguaLStrLs1Pool AguaLStrLs1Execution AguaLInternLsHandleFit
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerStringRead
 AguaCheckerFrontUniverseListMatch AguaCheckerFrontUniverseListFind AguaCheckerFrontUniverseListPush
 AguaCheckerFrontUniverseListIntern AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExtraConstructorFrame
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLFrontUniverseListStoreFrame
 AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInternLsPhysicalMeaning.
Local Opaque U W.

Theorem loaded graph fuel s offset length values final:
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 ExtraConstructorFrame CLevels 58(heap s)(heap final) /\locals final=locals s /\
 exists graph' value,values=[value] /\UniverseListsObserved graph'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListViewsExtend graph graph' /\physicalUniverseListView(heap final)value=Some(poolWords(heap s)offset length).
Proof.
 intros Store Run;apply(checker_intern_ls_arena graph fuel s offset length values final Store Run).
 apply(AguaLInternLsHandleFit.invocation AguaCheckerSourceProgram fuel AguaCheckerSourceData0000
  "intern_ls" "lit_hash" "ls_find" "ls_match" "limbs_eq" "ls_push"(W 0)(W 2147483648)
  s offset length(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)values final).
 - change(0<=2147483648);lia.
 - change(2147483648<=2147483648);lia.
 - exact Store.
 - exact checker_lit_hash_lookup.
 - exact checker_limbs_eq_lookup.
 - exact checker_ls_match_lookup.
 - exact checker_ls_find_lookup.
 - exact checker_ls_push_lookup.
 - exact checker_intern_ls_lookup.
 - exact Run.
Qed.

Theorem str_ls1 graph fuel s value values final:
 PoolOK(heap s)->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists graph' handle,values=[handle] /\UniverseListsObserved graph'(heap final) /\
 UniverseListColumns(heap final)(universeListsOpen graph')(persistentUniverseLists graph')(scratchUniverseLists graph') /\
 UniverseListViewsExtend graph graph' /\physicalUniverseListView(heap final)handle=Some[value].
Proof.
 intros Pool Bounds Store Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(universe_list_columns_pool_frame(heap s)(pushed(heap s)value)
  (universeListsOpen graph)(persistentUniverseLists graph)(scratchUniverseLists graph)
  (AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Store)as AppendedStore.
 destruct(loaded graph k(ready(State(heap s)(localsInit[value])))(poolTop(heap s))(W 1)returned called AppendedStore Call)
 as(Frame & Locals & graph' & handle & Returned & Observed & AfterStore & Extend & Read).
 rewrite Heap;exists graph',handle;split;[rewrite Values,Returned;reflexivity|].
 split;[exact Observed|split;[exact AfterStore|split;[exact Extend|]]].
 rewrite Read;f_equal.
 change([poolRead(pushed(heap s)value)(add(poolTop(heap s))(W 0))]=[value]).
 rewrite add_zero,Word;reflexivity.
Qed.
End AguaLInternLsPhysicalMeaning.
Print Assumptions AguaLInternLsPhysicalMeaning.loaded.
Print Assumptions AguaLInternLsPhysicalMeaning.str_ls1.
