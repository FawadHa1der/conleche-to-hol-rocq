(** All prior ordinary and inductive rows survive the concrete four-graph
    extension of a non-declaration frontend update. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontInductiveMixedFrame
 AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame AguaLFrontFullDeclarationArena.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontInitialParams AguaLFrontInductiveMixedFrame
 AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame AguaLFrontFullDeclarationArena.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationMixed.
Theorem full_declaration_mixed_arena names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' declarations:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names' levels' lists' graph' persistent' scratch' final handles' nameHandles' levelHandles' raw'->
 NameViewsExtend names names'->LevelViewsExtend levels levels'->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 words final(tier0 67)=words m(tier0 67)->words final(tier0 68)=words m(tier0 68)->ParamReady m->
 FullDeclarationArena levels m declarations->FullDeclarationArena levels' final declarations.
Proof.
 intros Before After NameViews LevelViews ListViews ExprViews RowArray ParamArray Ready[Count Rows];split.
 - unfold fullDeclarationCount,readWord in *;rewrite RowArray;exact Count.
 - intros index declaration Read;apply(full_declaration_row_prefix levels levels' m final(W(Z.of_nat index))declaration).
   + exact(inductive_mixed_readback names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
     m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' Before After NameViews LevelViews ListViews ExprViews).
   + exact Ready.
   + exact(param_ready_array m final ParamArray Ready).
   + intros i Bound;unfold readWord;rewrite ParamArray;reflexivity.
   + unfold readWord;rewrite ParamArray;lia.
   + intros field Bound;unfold readWord;rewrite RowArray;reflexivity.
   + exact(Rows index declaration Read).
Qed.
End AguaLFrontFullDeclarationMixed.
Print Assumptions AguaLFrontFullDeclarationMixed.full_declaration_mixed_arena.
