(** The exact lv_node call exposes source-level constructor children under
    the finite arena-or-temporary interpretation. No call result is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLFrontNameMeaning AguaLTemporaryLevelCode AguaLArenaLevelNodeGraph AguaLRuntimeLevelMeaning.
Import ListNotations X64Words AguaL AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelStores
 AguaLFrontNameMeaning AguaLTemporaryLevelCode AguaLArenaLevelNodeGraph AguaLRuntimeLevelMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRuntimeLevelView.
Definition sourceLevelTag value:=match value with
 |Syntax.LZero=>0|Syntax.LSucc _=>1|Syntax.LMax _ _=>2|Syntax.LIMax _ _=>3|Syntax.LParam _=>4 end.
Definition RuntimeLevelPayload levels m value left right:=match value with
 |Syntax.LZero=>left=W 0/\right=W 0
 |Syntax.LSucc child=>RuntimeLevelRead levels m left child/\right=W 0
 |Syntax.LMax a b|Syntax.LIMax a b=>RuntimeLevelRead levels m left a/\RuntimeLevelRead levels m right b
 |Syntax.LParam name=>FrontNameMeaning m left name/\right=W 0 end.
Theorem runtime_level_view p fuel levels s handle value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores levels(heap s)->RuntimeLevelRead levels(heap s)handle value->
 invoke p(exec p fuel)"lv_node"[handle]s=Ok(returned,final)->
 final=s/\exists left right,returned=[W(sourceLevelTag value);left;right]/\RuntimeLevelPayload levels(heap s)value left right.
Proof.
 intros Lookup Stores Read Run;destruct Read.
 all:destruct(runtime_level_node_execution _ _ _ _ _ _ _ _ Lookup Stores H Run)as[Final Returned].
 all:split;[exact Final|];cbn[levelNodeValues]in Returned;cbn[sourceLevelTag RuntimeLevelPayload];eexists;eexists;split;[exact Returned|auto].
Qed.
End AguaLRuntimeLevelView.
Print Assumptions AguaLRuntimeLevelView.runtime_level_view.
