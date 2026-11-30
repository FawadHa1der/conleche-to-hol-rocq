(** The original lv_node arena branch returns its literal constructor tag
    and exact stored children, preserving the full caller state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaLevelColumnCode AguaLFirstCallAccepted AguaLFrontIdGet AguaLExprViewCases AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry
 Syntax AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationBounds AguaLFrontLevelMeaning.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaLevelColumnCode AguaLFirstCallAccepted AguaLFrontIdGet AguaLExprViewCases AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry
 AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationBounds AguaLFrontLevelMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelNode.
Theorem front_level_handle_bound levels m handle level:FrontLevelMeaning levels m handle level->U handle<4294967296.
Proof.
 intros[nf[lf Read]];unfold denoteSyntaxLevel in Read.
 destruct(denoteLevel Syntax.Name(denoteMemorySyntaxName m nf)levels lf handle)as[tree|]eqn:Tree;[|discriminate].
 eapply level_denotes_bound;eapply denote_level_sound;exact Tree.
Qed.
Definition ArenaLevelPayload m handle tag left right:=
 (tag=W 0/\left=W 0/\right=W 0)\/
 (tag=W 1/\left=readWord m(tierA 6(handleTierWord handle))(handleIndexWord handle)/\right=W 0)\/
 (tag=W 2/\left=keyLow(readWord m(tierA 10(handleTierWord handle))(handleIndexWord handle))/\right=keyHigh(readWord m(tierA 10(handleTierWord handle))(handleIndexWord handle)))\/
 (tag=W 3/\left=keyLow(readWord m(tierA 12(handleTierWord handle))(handleIndexWord handle))/\right=keyHigh(readWord m(tierA 12(handleTierWord handle))(handleIndexWord handle)))\/
 (tag=W 4/\left=readWord m(tierA 14(handleTierWord handle))(handleIndexWord handle)/\right=W 0).
Local Opaque U W add evalBin eqb ld64 half32b exec invoke.
Theorem arena_level_node_body p k table s signal final:
 step p k(arenaLevelNodeBody table)s=Ok(signal,final)->heap final=heap s/\
 exists left right,signal=Returned[handleTagWord table(locals s 0);left;right]/\
 ArenaLevelPayload(heap s)(locals s 0)(handleTagWord table(locals s 0))left right.
Proof.
 unfold arenaLevelNodeBody,levelNodeCase,levelNodeCheck.
 cbn[step evalC evalCmp evalE evalArgs handleTagExpr handleTierExpr handleIndexExpr bind setLoc locals heap Nat.eqb].
 unfold ldc,checked,mapResult.
 change(evalBin BAnd(evalBin BShr(locals s 0)(W 26))(W 31))with(handleTagSelector(locals s 0)).
 destruct(getZ table(U(handleTagSelector(locals s 0))))as[tag|]eqn:Tag;cbn[bind setLoc locals heap Nat.eqb];[|discriminate].
 intro Run.
 repeat match type of Run with
 |context[if ?test then _ else _]=>let Test:=fresh "Test" in destruct test eqn:Test;cbn[bind heap locals setLoc Nat.eqb]in Run;try discriminate
 |context[ld64 ?memory ?array ?index]=>let Read:=fresh "Read" in destruct(ld64 memory array index)eqn:Read;cbn[bind heap locals setLoc Nat.eqb]in Run;try discriminate
 end.
 all:injection Run as Signal State;subst signal final;split;[reflexivity|].
 all:unfold handleTagWord,getD;rewrite Tag.
 all:match goal with H:eqb ?tag ?value=true|-_=>apply eqb_spec in H;rewrite H end.
 all:eexists;eexists;split;[reflexivity|unfold ArenaLevelPayload,handleTierWord,handleIndexWord].
 all:repeat match goal with H:ld64 ?m ?a ?i=Ok ?v|-_=>let E:=fresh "Value" in pose proof(front_id_ld64 m a i v H)as E;clear H;rewrite E end.
 all:rewrite ?half_low,?half_high;auto 8.
Qed.
Theorem arena_level_node p fuel table s handle returned final:
 lookup p "lv_node"=Some(exactLevelNode table)->U handle<4294967296->
 invoke p(exec p fuel)"lv_node"[handle]s=Ok(returned,final)->final=s/\
 exists left right,returned=[handleTagWord table handle;left;right]/\ArenaLevelPayload(heap s)handle(handleTagWord table handle)left right.
Proof.
 intros Lookup Small Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelNode table)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body.
 change(body(exactLevelNode table))with(levelNodeBody table)in Body.
 unfold levelNodeBody in Body;cbn[step evalC evalCmp evalE evalArgs bind heap locals localsInit nth]in Body.
 rewrite(arena_handle_low handle Small),X64Words.eqb_refl in Body;cbn[negb bind]in Body.
 destruct(arena_level_node_body p(exec p fuel)table(State(heap s)(localsInit[handle]))signal last Body)as[Memory[left[right[Signal Payload]]]].
 subst signal final;cbn[heap locals localsInit nth retVal]in Memory,Payload,Returned;rewrite Memory.
 split;[destruct s;reflexivity|exists left,right;auto].
Qed.
End AguaLArenaLevelNode.
Print Assumptions AguaLArenaLevelNode.arena_level_node.
