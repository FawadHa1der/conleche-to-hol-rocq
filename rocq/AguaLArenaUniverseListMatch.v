(** Actual level-list matching checks the stored hash and length before
    calling the proved physical pool equality function. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsFunction AguaLArenaUniverseListMatchCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaPoolEquality AguaLArenaStringReadCode AguaLArenaLimbsFunction AguaLArenaUniverseListMatchCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListMatch.
Definition universeListMatchValue m t i o l h:=
 eqb(field(constructorSchema CLevels)m t i(W 2))h &&eqb(field(constructorSchema CLevels)m t i(W 1))l &&
 poolEq m(field(constructorSchema CLevels)m t i(W 0))o l(W 0).
Local Opaque U W.
Theorem universe_list_match_function p eqName fuel s r final:lookup p eqName=Some exactLimbsEq->
 exec p fuel(body(exactUniverseListMatch eqName))s=Ok(r,final)->heap final=heap s /\
 r=Returned[if universeListMatchValue(heap s)(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)then W 1 else W 0].
Proof.
 intro Lookup;destruct fuel as[|fuel];[discriminate|].
 cbn[exec exactUniverseListMatch body step evalC evalCmp evalE evalBin bind setLoc locals heap];fold mul add.
 unfold ld64,checked;cbn[heap locals Nat.eqb].
 destruct(getZ(words(heap s)(tierA 39(locals s 0)))(U(add(mul(locals s 1)(W 3))(W 2))))as[h|]eqn:Hash;
 cbn[bind setLoc locals heap Nat.eqb];[|discriminate].
 destruct(eqb h(locals s 4))eqn:H;cbn[negb bind setLoc locals heap Nat.eqb].
 - destruct(getZ(words(heap s)(tierA 39(locals s 0)))(U(add(mul(locals s 1)(W 3))(W 1))))as[l|]eqn:Length;
   cbn[bind setLoc locals heap Nat.eqb];[|discriminate].
   destruct(eqb l(locals s 3))eqn:L;cbn[negb bind setLoc locals heap Nat.eqb].
   + cbn[evalArgs evalE evalBin bind setLoc locals heap Nat.eqb];fold add mul;unfold ld64,checked;cbn[heap locals Nat.eqb].
     destruct(getZ(words(heap s)(tierA 39(locals s 0)))(U(mul(locals s 1)(W 3))))as[o|]eqn:Offset;
     cbn[bind setLoc locals heap Nat.eqb];[|discriminate].
     set(ready:=setLoc s 5(mul(locals s 1)(W 3))).
     destruct(invoke p(exec p fuel)eqName[o;locals s 2;locals s 3]ready)as[[values mid]|error]eqn:Call;
     cbn[bind setLoc locals heap Nat.eqb];[|discriminate].
     destruct(limbs_invoke p eqName fuel ready o(locals s 2)(locals s 3)values mid Lookup Call)as[Values State].
     subst values mid;cbn[setLocs setLoc locals hd tl evalArgs evalE bind].
     intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
     unfold universeListMatchValue,field,address,readWord,getD;cbn[constructorSchema recordArray recordWidth].
     rewrite add_zero,Hash,Length,Offset,H,L;reflexivity.
   + cbn[evalArgs evalE bind];intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
     unfold universeListMatchValue,field,address,readWord,getD;cbn[constructorSchema recordArray recordWidth].
     rewrite Hash,Length,H,L;reflexivity.
 - cbn[evalArgs evalE bind];intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
   unfold universeListMatchValue,field,address,readWord,getD;cbn[constructorSchema recordArray recordWidth].
   rewrite Hash,H;reflexivity.
Qed.
Theorem universe_list_match_invoke p name eqName fuel s t i o l h values final:
 lookup p eqName=Some exactLimbsEq->lookup p name=Some(exactUniverseListMatch eqName)->
 invoke p(exec p fuel)name[t;i;o;l;h]s=Ok(values,final)->
 values=[if universeListMatchValue(heap s)t i o l h then W 1 else W 0] /\final=s.
Proof.
 intros Eq Lookup Run;apply invoke_body with(fd:=exactUniverseListMatch eqName)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]].
 destruct(universe_list_match_function p eqName fuel(State(heap s)(localsInit[t;i;o;l;h]))r last Eq Body)as[Memory Signal].
 subst r;cbn[retVal]in Values;split;[exact Values|];subst final;rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLArenaUniverseListMatch.
Print Assumptions AguaLArenaUniverseListMatch.universe_list_match_invoke.
