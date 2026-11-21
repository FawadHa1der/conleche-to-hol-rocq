(** The complete declaration history survives unrelated source additions,
    including graph growth that changes the physical universe reader. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontDeclArena AguaLFrontDeclMixedRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontDeclArena AguaLFrontDeclMixedRow.
Unset Implicit Arguments.
Module AguaLFrontDeclMixedArena.
Theorem declaration_mixed_arena names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names' levels' lists' graph' persistent' scratch' final handles' nameHandles' levelHandles' raw'->
 NameViewsExtend names names'->LevelViewsExtend levels levels'->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 words final(tier0 67)=words m(tier0 67)->words final(tier0 68)=words m(tier0 68)->
 DeclarationArena levels m declarations->DeclarationArena levels' final declarations.
Proof.
 intros Before After NameViews LevelViews ListViews ExprViews RowArray ParamArray[Count Rows];split.
 - unfold declarationCount,readWord in *;rewrite RowArray;exact Count.
 - intros index declaration Read.
   exact(live_declaration_mixed_row names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
   m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw'(W(Z.of_nat index))declaration
   Before After NameViews LevelViews ListViews ExprViews RowArray ParamArray(Rows index declaration Read)).
Qed.
End AguaLFrontDeclMixedArena.
Print Assumptions AguaLFrontDeclMixedArena.declaration_mixed_arena.
