(** Actual singleton-list allocation with its child flag derived from the
    concrete level-store projection and upstream ConstT2 leaf invariants.
    The final state retains those premises and the allocation bounds needed
    for subsequent calls. This is still a component of CoreRef: full concrete
    name denotation, store well-formedness and all semantic CoreS fields are
    separate obligations, as is native execution of the compiled checker. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore AguaLArenaTypedExprStore
 AguaLArenaTypedCoreState AguaLArenaTypedState AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelFlag AguaLStrLs1ArenaOperation AguaLStrLs1InvariantOperation AguaLStrLs1Bounds
 AguaLArenaUniverseListTypedIntern
 AguaLStrLs1Pool AguaLStrLs1Execution AguaLCoreGrowth AguaLFrontStrPutPool
 AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListStateFrame
 AguaLFrontConstantPrefixFrame AguaCheckerSourceProgram AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore AguaLArenaTypedExprStore
 AguaLArenaTypedCoreState AguaLArenaTypedState AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelFlag AguaLStrLs1ArenaOperation AguaLStrLs1Pool AguaLStrLs1Execution
 AguaLArenaUniverseListTypedIntern
 AguaLCoreGrowth AguaLFrontStrPutPool AguaLFrontUniverseListStoreFrame
 AguaLFrontUniverseListStateFrame AguaLFrontConstantPrefixFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1ArenaState.

Theorem allocation_bounds lists fuel s value values final:
 PoolOK(heap s)->NamePoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 PoolOK(heap final) /\ NamePoolBounded(heap final) /\ UniverseListPoolBounded(heap final).
Proof.
 Local Opaque U W add.
 intros Pool Names Lists Columns Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(AguaLStrLs1Pool.frame(heap s)value)as Frame.
 assert(Next:U(poolTop(pushed(heap s)value))=U(poolTop(heap s))+1).
 { rewrite Top;exact(AguaLStrLs1Bounds.unsigned_next(heap s)Pool). }
 assert(Monotone:U(poolTop(heap s))<=U(poolTop(pushed(heap s)value)))by lia.
 pose proof(checker_intern_ls_constructor_frame k(ready(State(heap s)(localsInit[value])))
  (poolTop(heap s))(W 1)returned called Call)as Intern.
 rewrite Heap;split.
 - eapply universe_list_storage_pool.
   + exact(checker_universe_list_storage_frame k "intern_ls"[poolTop(heap s);W 1]
      (ready(State(heap s)(localsInit[value])))returned called eq_refl Call).
   + exact AppendedPool.
 - split.
   + apply universe_list_extra_name_bounded with(m:=pushed(heap s)value);[exact Intern|].
     exact(string_write_pool_bounded _ _ Frame Monotone Names).
   + apply(ConLeche.AguaCheckerFrontConstantLists.checker_intern_ls_bounded lists k(ready(State(heap s)(localsInit[value])))
      (poolTop(heap s))(W 1)returned called).
     * exact(universe_list_columns_pool_frame _ _ _ _ _ Frame Prefix Lists Columns).
     * exact(universe_list_pool_bounded_frame _ _ Frame Monotone Lists).
     * change(U(poolTop(heap s))+1<=U(poolTop(pushed(heap s)value)));lia.
     * exact Call.
Qed.

Theorem loaded names levels a mixHash fuel s value values final nameFuel levelFuel level:
 PoolOK(heap s)->NamePoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 NameLevelInvariant names levels(heap s)->ListStoreColumns(heap s)a->
 levels=lStoreGraph(lsLevels(eLists(arenaStore a)))->
 LevelLeafFlags(lsLevels(eLists(arenaStore a)))->
 denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel value=Some level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists result h a', values=[result] /\ U result<hmodulus /\ decode result=h /\
 internLsNode mixHash[@decode LevelKind value]a=ArenaOK(h,a') /\
 ListStoreColumns(heap final)a' /\ NameLevelInvariant names levels(heap final) /\
 denoteMemoryUniverseList levels(heap final)nameFuel levelFuel result=Some[level] /\
 LsStep a a' /\ arenaMemos a'=arenaMemos a /\
 levels=lStoreGraph(lsLevels(eLists(arenaStore a'))) /\
 LevelLeafFlags(lsLevels(eLists(arenaStore a'))) /\
 PoolOK(heap final) /\ NamePoolBounded(heap final) /\ UniverseListPoolBounded(heap final) /\
 CoreStackKept(heap s)(heap final).
Proof.
 Local Opaque U W typedListInternChecked.
 intros Pool NameBounds ListBounds Names Columns Projection Leaves Input Run.
 set(lss:=eLists(arenaStore a)).
 assert(Flag:levelHasParameter(lStoreDerived(lsLevels lss)(@decode LevelKind value))=syntaxHasParam level).
 { apply(typed_level_syntax_flag_equations(denoteMemorySyntaxName(heap s)nameFuel)(lsLevels lss)levelFuel value level Leaves).
   - unfold lss;rewrite <-Projection;exact(invariant_metadata _ _ _ Names).
   - unfold lss;rewrite <-Projection;exact Input. }
 set(hash:=mixHash(levelHash(lStoreDerived(lsLevels lss)(@decode LevelKind value)))(W 13)).
 assert(Der:lsDerOfView mixHash lss [@decode LevelKind value]=LevelDerived hash(syntaxHasParam level)).
 { rewrite ls_der_of_view_singleton,Flag;reflexivity. }
 destruct(AguaLStrLs1InvariantOperation.loaded names levels (lsScratchOn lss)(lsPers lss)(lsScr lss)
  fuel s value values final nameFuel levelFuel level hash Pool NameBounds ListBounds Names Columns Input Run)
 as(result & h & p & q & Values & Fit & Decoded & Typed & AfterColumns & AfterNames & Read & Stack).
 set(lss':=withLsTables lss p q).
 assert(Checked:lsStoreInternChecked mixHash lss [@decode LevelKind value]=Some(h,lss')).
 { rewrite ls_store_intern_checked_tables,Der,Typed;reflexivity. }
 set(a':=withArenaLists a lss').
 assert(Abstract:internLsNode mixHash[@decode LevelKind value]a=ArenaOK(h,a')).
 { apply intern_ls_node_success;exact Checked. }
 pose proof(intern_ls_node_step mixHash [@decode LevelKind value]a h a' Abstract)as Step.
 destruct(intern_ls_node_fields mixHash [@decode LevelKind value]a h a' Abstract)
 as(Memos & Caches & Pins & Pers & Scr & On & Levels & LsOn).
 set(lists:=UniverseListGraph(lsTableWords(lsPers lss))(lsTableWords(lsScr lss))(lsScratchOn lss)).
 destruct(allocation_bounds lists fuel s value values final Pool NameBounds ListBounds Columns Run)
 as(AfterPool & AfterNameBounds & AfterListBounds).
 assert(AfterProjection:levels=lStoreGraph(lsLevels(eLists(arenaStore a'))))by(rewrite Levels;exact Projection).
 assert(AfterLeaves:LevelLeafFlags(lsLevels(eLists(arenaStore a'))))by(rewrite Levels;exact Leaves).
 exists result,h,a';split;[exact Values|split;[exact Fit|split;[exact Decoded|split;[exact Abstract|]]]].
 split;[exact AfterColumns|tauto].
Qed.

End AguaLStrLs1ArenaState.
Print Assumptions AguaLStrLs1ArenaState.allocation_bounds.
Print Assumptions AguaLStrLs1ArenaState.loaded.
