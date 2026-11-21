(** One original nat_mad update consumes the current limb, writes its exact
    low result, and preserves both preceding limbs and the unread tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontNatMadArithmetic AguaLFrontNatMadModel AguaLFrontNatPoolWrite.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontNatMadArithmetic AguaLFrontNatMadModel AguaLFrontNatPoolWrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadSlice.
Definition PoolLimbSlice m offset first(xs:list word):=forall j,(j<List.length xs)%nat->
 poolRead m(add offset(W(Z.of_nat(first+j))))=nth j xs(W 0).
Local Opaque U W add poolTier poolIndex.
Theorem nat_mad_next_slice m offset multiplier carry first x xs value final:
 U(poolIndex offset)+Z.of_nat(first+List.length(x::xs))<1099511627776->PoolLimbSlice m offset first(x::xs)->
 natMadNext m offset multiplier carry(W(Z.of_nat first))(poolTier offset)(poolIndex offset)=Some(value,final)->
 value=madCarry x multiplier carry /\PoolLimbSlice final offset(Datatypes.S first)xs /\
 poolRead final(add offset(W(Z.of_nat first)))=madLow x multiplier carry /\
 forall j,(j<first)%nat->poolRead final(add offset(W(Z.of_nat j)))=poolRead m(add offset(W(Z.of_nat j))).
Proof.
 intros Fits Slice Model;unfold natMadNext in Model.
 destruct(getZ(words m(tierA 0(poolTier(add offset(W(Z.of_nat first))))))
 (U(poolIndex(add offset(W(Z.of_nat first))))))as[old|]eqn:Read;[|discriminate].
 destruct(bound(add(poolIndex offset)(W(Z.of_nat first)))(words m(tierA 0(poolTier offset))))eqn:Write;[|discriminate].
 assert(Head:old=x).
 { pose proof(Slice 0%nat ltac:(cbn[List.length];lia))as Head;rewrite Nat.add_0_r in Head;cbn[nth]in Head.
   unfold poolRead,readWord,getD in Head;rewrite Read in Head;exact Head. }
 subst old;injection Model as Value Final;subst value final;split;[reflexivity|split].
 - intros j Inside;rewrite(pool_limb_write m offset first(Datatypes.S first+j)(madLow x multiplier carry))by(cbn[List.length]in Fits;lia||exact Write).
   rewrite(proj2(Nat.eqb_neq _ _))by lia.
   replace(Datatypes.S first+j)%nat with(first+Datatypes.S j)%nat by lia;exact(Slice(Datatypes.S j)ltac:(cbn[List.length];lia)).
 - split.
   + rewrite(pool_limb_write m offset first first(madLow x multiplier carry))by(cbn[List.length]in Fits;lia||exact Write);rewrite Nat.eqb_refl;reflexivity.
   + intros j Before;rewrite(pool_limb_write m offset first j(madLow x multiplier carry))by(cbn[List.length]in Fits;lia||exact Write).
     rewrite(proj2(Nat.eqb_neq _ _))by lia;reflexivity.
Qed.
End AguaLFrontNatMadSlice.
Print Assumptions AguaLFrontNatMadSlice.nat_mad_next_slice.
