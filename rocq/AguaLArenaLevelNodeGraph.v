(** The exact physical lv_node result is the node of the existing finite
    level graph. Complete stored rows discharge every payload equation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta
 AguaLArenaHandleDecodedRead AguaLArenaHandleTagTable AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields AguaLArenaPackKey
 AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelStores AguaLArenaLevelFreshRows
 AguaLArenaExprViewProjection AguaLTemporaryLevelCode AguaLArenaLevelNode AguaLArenaLevelNodeRows.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta
 AguaLArenaHandleDecodedRead AguaLArenaHandleTagTable AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields AguaLArenaPackKey
 AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelStores AguaLArenaLevelFreshRows
 AguaLArenaExprViewProjection AguaLTemporaryLevelCode AguaLArenaLevelNode AguaLArenaLevelNodeRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelNodeGraph.
Definition levelNodeValues node:=match node with
 |NodeZero=>[W 0;W 0;W 0]|NodeSucc child=>[W 1;child;W 0]|NodeMax lhs rhs=>[W 2;lhs;rhs]
 |NodeIMax lhs rhs=>[W 3;lhs;rhs]|NodeParam name=>[W 4;name;W 0]end.
Definition LevelNodePayload m handle node:=match node with
 |NodeZero=>True
 |NodeSucc child=>readWord m(tierA 6(handleTierWord handle))(handleIndexWord handle)=child
 |NodeMax lhs rhs=>keyLow(readWord m(tierA 10(handleTierWord handle))(handleIndexWord handle))=lhs/\keyHigh(readWord m(tierA 10(handleTierWord handle))(handleIndexWord handle))=rhs
 |NodeIMax lhs rhs=>keyLow(readWord m(tierA 12(handleTierWord handle))(handleIndexWord handle))=lhs/\keyHigh(readWord m(tierA 12(handleTierWord handle))(handleIndexWord handle))=rhs
 |NodeParam name=>readWord m(tierA 14(handleTierWord handle))(handleIndexWord handle)=name end.
Local Opaque U W add mul eqb decode isWide tier index.
Theorem arena_level_node_projection graph m handle node datum:
 LevelStores graph m->levelView graph handle=Some(node,datum)->
 handleTagWord arenaTagTable handle=W(levelNodeTag node)/\LevelNodePayload m handle node.
Proof.
 intros Stores View;unfold levelView in View.
 destruct(U handle<?hmodulus)eqn:Fit;[apply Z.ltb_lt in Fit|discriminate].
 destruct(isWide(@decode LevelKind handle))eqn:Shape;cbn[negb andb]in View;[discriminate|].
 destruct((tier(@decode LevelKind handle)=?0)||levelScratchOpen graph);[|discriminate].
 destruct(narrow_field_bounds LevelKind(decode handle)Shape)as[G[T IndexBound]].
 assert(TW:U(W(tier(@decode LevelKind handle)))=tier(@decode LevelKind handle))by(apply word_constant_value;unfold wordModulus;lia).
 assert(IW:U(W(index(@decode LevelKind handle)))=index(@decode LevelKind handle))by(apply word_constant_value;unfold wordModulus;lia).
 destruct(level_node_stored_fields graph m(W(tier(@decode LevelKind handle)))(W(index(@decode LevelKind handle)))(tag(@decode LevelKind handle))node datum
 Stores ltac:(rewrite TW;lia)ltac:(rewrite TW,IW;exact View))as[Tag Payload].
 destruct(narrow_decoded_read LevelKind handle Fit Shape)as[TagWord[Tier Index]].
 split;[rewrite TagWord,Tag;reflexivity|].
 destruct node;cbn[LevelNodePayload LevelStoredPayload]in *;try exact I;
 rewrite Tier,Index;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
 cbn[constructorSchema recordArray recordWidth]in Payload;rewrite unit_field_index in Payload;exact Payload.
Qed.
Theorem arena_level_node_graph p fuel graph s handle node datum returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->LevelStores graph(heap s)->levelView graph handle=Some(node,datum)->
 invoke p(exec p fuel)"lv_node"[handle]s=Ok(returned,final)->final=s/\returned=levelNodeValues node.
Proof.
 intros Lookup Stores View Run.
 destruct(arena_level_node p fuel arenaTagTable s handle returned final Lookup(level_view_fit _ _ _ _ View)Run)as[Final[left[right[Returned Payload]]]].
 destruct(arena_level_node_projection graph(heap s)handle node datum Stores View)as[Tag Fields].
 split;[exact Final|rewrite Tag in Returned,Payload;rewrite Returned].
 destruct node;cbn[levelNodeTag LevelNodePayload levelNodeValues]in Fields|-*;unfold ArenaLevelPayload in Payload.
 all:destruct Payload as[[Tag'[Left Right]]|[[Tag'[Left Right]]|[[Tag'[Left Right]]|[[Tag'[Left Right]]|[Tag'[Left Right]]]]]].
 all:cbn[levelNodeTag]in Tag';try discriminate Tag'.
 all:try destruct Fields as[A B];rewrite Left,Right;try rewrite Fields;try rewrite A,B;reflexivity.
Qed.
End AguaLArenaLevelNodeGraph.
Print Assumptions AguaLArenaLevelNodeGraph.arena_level_node_graph.
