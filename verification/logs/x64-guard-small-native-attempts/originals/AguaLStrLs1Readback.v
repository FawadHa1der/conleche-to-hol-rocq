(** Successful actual str_ls1 execution preserves every previously decoded
    full expression, including names, levels, universe lists and literals.
    A post-state decoding fuel is derived from the preserved meaning. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaExprObservation
 AguaLArenaFullExprMemory AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback
 AguaLStrLs1Preservation AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaExprObservation
 AguaLArenaFullExprMemory AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLStrLs1Readback.

Theorem loaded names levels expressions lists fuel s value values final:
 PoolOK(heap s)->NamePoolBounded(heap s)->LiteralPoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 NameLevelState names levels(heap s)->ExprObserved expressions(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 forall nameFuel levelFuel expressionFuel handle expression,
 denoteFullMemoryExpr levels(heap s)nameFuel levelFuel expressionFuel handle=Some expression->
 exists finalFuel,denoteFullMemoryExpr levels(heap final)nameFuel levelFuel finalFuel handle=Some expression.
Proof.
 intros Pool NameBounds LiteralBounds ListBounds Names Exprs Store Run.
 destruct(AguaLStrLs1Preservation.loaded names levels expressions lists fuel s value values final
  Pool NameBounds LiteralBounds ListBounds Names Exprs Store Run)
 as(AfterPool & AfterNames & AfterExprs & Prefix & Word & Top & Erec & lists' & result & Values & Observed & AfterStore & Extend).
 intros nameFuel levelFuel expressionFuel handle expression Read.
 pose proof(full_memory_expr_readback levels expressions(heap s)nameFuel levelFuel expressionFuel handle expression Exprs Read)as Meaning.
 apply(full_type_readback levels expressions(heap final)nameFuel levelFuel handle expression AfterExprs).
 apply(full_memory_expr_meaning_extend names levels lists lists' expressions expressions(heap s)(heap final)
  nameFuel levelFuel nameFuel levelFuel(state_names _ _ _ Names)(state_names _ _ _ AfterNames)
  (universe_list_store_observed lists(heap s)(proj1 Store))Observed Extend
  (fun _ _ H=>H)(le_n _)(le_n _)handle expression Meaning).
Qed.
End AguaLStrLs1Readback.
Print Assumptions AguaLStrLs1Readback.loaded.
