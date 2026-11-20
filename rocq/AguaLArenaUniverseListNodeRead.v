(** Successful actual ls_node exposes exactly its physical offset and length
    after all source guards, and restores its caller without changing memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaLevelColumnCode AguaLArenaUniverseListNodeCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaLevelColumnCode AguaLArenaUniverseListNodeCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListNodeRead.
Local Opaque U W.
Theorem universe_list_node_body p k table s r final:
 step p k(body(exactUniverseListNode table))s=Ok(r,final)->heap final=heap s /\
 r=Returned[field(constructorSchema CLevels)(heap s)(handleTierWord(locals s 0))(handleIndexWord(locals s 0))(W 0);
            field(constructorSchema CLevels)(heap s)(handleTierWord(locals s 0))(handleIndexWord(locals s 0))(W 1)].
Proof.
 cbn[exactUniverseListNode body step].
 match goal with|-context[evalC ?c ?st]=>destruct(evalC c st)as[b|err]eqn:Tag;cbn[bind];[|discriminate]end.
 destruct b;cbn[step evalE bind];[discriminate|].
 cbn[handleTierExpr handleIndexExpr evalE bind].
 match goal with|-context[evalC ?c ?st]=>destruct(evalC c st)as[b|err]eqn:Open;cbn[bind];[|discriminate]end.
 destruct b;cbn[step evalE bind];[discriminate|].
 match goal with|-context[evalC ?c ?st]=>destruct(evalC c st)as[b|err]eqn:Count;cbn[bind];[|discriminate]end.
 destruct b;cbn[step evalArgs evalE bind];[discriminate|].
 cbn[setLoc locals heap Nat.eqb];unfold ld64,checked.
 match goal with|-context[getZ ?xs ?i]=>destruct(getZ xs i)as[offset|]eqn:Offset;cbn[bind];[|discriminate]end.
 match goal with|-context[getZ ?xs ?i]=>destruct(getZ xs i)as[len|]eqn:Length;cbn[bind];[|discriminate]end.
 intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
 unfold field,address,readWord,getD;cbn[constructorSchema recordArray recordWidth];rewrite add_zero.
 unfold handleTierWord,handleIndexWord;cbn[evalBin]in Offset,Length;cbn[evalBin];rewrite Offset,Length;reflexivity.
Qed.
Theorem universe_list_node_invoke p name table fuel s h values final:lookup p name=Some(exactUniverseListNode table)->
 invoke p(exec p fuel)name[h]s=Ok(values,final)->final=s /\
 values=[field(constructorSchema CLevels)(heap s)(handleTierWord h)(handleIndexWord h)(W 0);
         field(constructorSchema CLevels)(heap s)(handleTierWord h)(handleIndexWord h)(W 1)].
Proof.
 intros Lookup Run;apply invoke_body with(fd:=exactUniverseListNode table)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 destruct(universe_list_node_body p(exec p fuel)table(State(heap s)(localsInit[h]))r last Body)as[Memory Signal].
 subst r;cbn[retVal]in Values;split;[subst final;rewrite Memory;destruct s;reflexivity|exact Values].
Qed.
End AguaLArenaUniverseListNodeRead.
Print Assumptions AguaLArenaUniverseListNodeRead.universe_list_node_invoke.
