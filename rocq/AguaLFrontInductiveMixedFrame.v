(** Original mixed graph extensions retain every full inductive row when
    their declaration and permanent-record arrays are unchanged. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontDeclMixedMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontDeclPushGeometry AguaLFrontInductiveReadbackFrame AguaLFrontInductiveLiveRow AguaLFrontInductiveRowPrefix.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontDeclMixedMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontDeclPushGeometry AguaLFrontInductiveReadbackFrame AguaLFrontInductiveLiveRow AguaLFrontInductiveRowPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMixedFrame.
Theorem inductive_mixed_readback names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw':
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names' levels' lists' graph' persistent' scratch' final handles' nameHandles' levelHandles' raw'->
 NameViewsExtend names names'->LevelViewsExtend levels levels'->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 InductiveReadbackFrame levels levels' m final.
Proof.
 intros Before After NameViews LevelViews ListViews ExprViews;constructor.
 - exact(declaration_mixed_name_frame names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
   m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' Before After NameViews).
 - exact(declaration_mixed_expression_frame names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
   m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' Before After NameViews LevelViews ListViews ExprViews).
Qed.
Theorem inductive_mixed_row levels nextLevels m final row lower infos params:
 InductiveReadbackFrame levels nextLevels m final->ParamReady final->
 words final(tier0 67)=words m(tier0 67)->words final(tier0 68)=words m(tier0 68)->
 LivePermanentIndRow levels m row lower infos params->LivePermanentIndRow nextLevels final row lower infos params.
Proof.
 intros Frame Ready Rows Params Old;apply(live_inductive_row_prefix levels nextLevels m final row lower infos params Frame Ready);[| | |exact Old].
 - intros i Bound;unfold readWord;rewrite Params;reflexivity.
 - unfold readWord;rewrite Params;lia.
 - intros field Bound;unfold readWord;rewrite Rows;reflexivity.
Qed.
End AguaLFrontInductiveMixedFrame.
Print Assumptions AguaLFrontInductiveMixedFrame.inductive_mixed_row.
