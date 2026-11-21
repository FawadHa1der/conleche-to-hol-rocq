(** A retained declaration row keeps all nested physical meanings across
    mixed arena extension when its row and parameter arrays are untouched. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclMixedMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLArenaLevelGraphExtension AguaLArenaUniverseListGraph AguaLArenaExprBvarExtension
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclMixedMeaning.
Unset Implicit Arguments.
Module AguaLFrontDeclMixedRow.
Theorem live_declaration_mixed_row names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' index declaration:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names' levels' lists' graph' persistent' scratch' final handles' nameHandles' levelHandles' raw'->
 NameViewsExtend names names'->LevelViewsExtend levels levels'->UniverseListViewsExtend lists lists'->ExprViewsExtend graph graph'->
 words final(tier0 67)=words m(tier0 67)->words final(tier0 68)=words m(tier0 68)->
 LiveDeclarationRow levels m index declaration->LiveDeclarationRow levels' final index declaration.
Proof.
 intros Before After NameViews LevelViews ListViews ExprViews Rows Params Old.
 assert(Row:declarationRow final index=declarationRow m index).
 { unfold declarationRow,readWord;rewrite Rows;reflexivity. }
 unfold LiveDeclarationRow in *;rewrite Row.
 destruct Old as[[cv[value[[Name[Parameters TypeRead]][Form Body]]]]Slice].
 assert(NameFrame:forall h n,FrontNameMeaning m h n->FrontNameMeaning final h n).
 { exact(declaration_mixed_name_frame names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' Before After NameViews). }
 assert(ExprFrame:forall h e,FullExpressionReadback levels m h e->FullExpressionReadback levels' final h e).
 { exact(declaration_mixed_expression_frame names names' levels levels' lists lists' graph graph' persistent persistent' scratch scratch'
 m final handles handles' nameHandles nameHandles' levelHandles levelHandles' raw raw' Before After NameViews LevelViews ListViews ExprViews). }
 assert(ParameterFrame:forall base count,paramWords final base count=paramWords m base count).
 { intros base count;unfold paramWords,readWord;rewrite Params;reflexivity. }
 split;[exists cv,value;split|unfold ParamSlice,readWord in *;rewrite Params;exact Slice].
 - split;[apply NameFrame;exact Name|split].
   + rewrite ParameterFrame;clear -Parameters NameFrame;induction Parameters;constructor;auto.
   + apply ExprFrame;exact TypeRead.
 - split;[exact Form|intro Has;apply ExprFrame,Body;exact Has].
Qed.
End AguaLFrontDeclMixedRow.
Print Assumptions AguaLFrontDeclMixedRow.live_declaration_mixed_row.
