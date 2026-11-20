(** Finite two-tier level-list nodes with their exact sequence of level
    handles. This is the CLevels arena, distinct from individual level nodes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListGraph.
Definition universeListRows:=table(list word)(handle LevelsKind)word.
Record universeListGraph:=UniverseListGraph{
 persistentUniverseLists:universeListRows;scratchUniverseLists:universeListRows;universeListsOpen:bool
}.
Definition emptyUniverseListGraph:=UniverseListGraph(empty _ _ _)(empty _ _ _)false.
Definition universeListRowsAt graph t:=if t=?0 then persistentUniverseLists graph else scratchUniverseLists graph.
Definition universeListView graph h:=
 if U h<?hmodulus then let d:=@decode LevelsKind h in
 if(tier d=?0)||universeListsOpen graph then
 if isWide d then None else if tag d=?0 then
 nth_error(nodes(universeListRowsAt graph(tier d)))(Z.to_nat(index d))else None else None else None.
Definition UniverseListViewsExtend before after:=forall h levels,universeListView before h=Some levels->universeListView after h=Some levels.
End AguaLArenaUniverseListGraph.
