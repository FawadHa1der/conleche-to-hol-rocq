(** Earlier declaration leaves retain their exact physical interpretation
    when name, universe, universe-list and expression arenas all extend. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable
 AguaLFrontFullTypeReadback AguaLFrontMixedMemoryExprFrame AguaLFrontNameMeaning AguaLFrontDeclRowMeaning.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontFullMemoryExprTable
 AguaLFrontFullTypeReadback AguaLFrontMixedMemoryExprFrame AguaLFrontNameMeaning AguaLFrontDeclRowMeaning.
Unset Implicit Arguments.
Module AguaLFrontDeclMixedMeaning.
Theorem declaration_mixed_name_frame names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw':
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names' levels' lists' graph' persistent' scratch' final handles' nameHandles' levelHandles' raw'->
 NameViewsExtend names names'->forall h name,FrontNameMeaning m h name->FrontNameMeaning final h name.
Proof.
 intros Before After Views h name[fuel Read];exists fuel.
 exact(name_memory_syntax_extend names names' m final fuel h name
 (state_names _ _ _(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before)))
 (state_names _ _ _(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After)))Views Read).
Qed.
Theorem declaration_mixed_expression_frame names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw':
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names' levels' lists' graph' persistent' scratch' final handles' nameHandles' levelHandles' raw'->
 NameViewsExtend names names'->LevelViewsExtend levels levels'->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 forall h value,FullExpressionReadback levels m h value->FullExpressionReadback levels' final h value.
Proof.
 intros[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals]
 [[Shared' Pool' NameBounds' LitBounds' ListBounds' Lists' Observed' Stores' Consts' Exprs' Levels' Names']Literals']
 NameViews LevelViews ListViews ExprViews h value[nf[lf[ef Read]]].
 pose proof(full_memory_expr_readback levels graph m nf lf ef h value Observed Read)as Meaning.
 pose proof(mixed_memory_expr_meaning names names' levels levels' lists lists' graph graph' m final nf lf
 (state_names _ _ _ Shared)(state_names _ _ _ Shared')NameViews LevelViews
 (universe_list_store_observed lists m(proj1 Lists))(universe_list_store_observed lists' final(proj1 Lists'))
 ListViews ExprViews h value Meaning)as After.
 destruct(full_type_readback levels' graph' final nf lf h value Observed' After)as[ef' Read'];exists nf,lf,ef';exact Read'.
Qed.
End AguaLFrontDeclMixedMeaning.
Print Assumptions AguaLFrontDeclMixedMeaning.declaration_mixed_expression_frame.
