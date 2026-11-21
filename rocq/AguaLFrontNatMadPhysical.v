(** The complete checked physical nat_mad loop realizes the mathematical
    multiword update, including exact final limbs and preserved prefix cells. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLArenaHandleBitOps
 AguaLFrontNatMadArithmetic AguaLFrontNatMadWords AguaLFrontNatMadModel AguaLFrontNatMadSlice.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLArenaHandleBitOps
 AguaLFrontNatMadArithmetic AguaLFrontNatMadWords AguaLFrontNatMadModel AguaLFrontNatMadSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadPhysical.
Local Opaque U W add poolTier poolIndex poolRead.
Theorem nat_mad_physical xs:forall fuel m offset length multiplier carry first value final,
 U length=Z.of_nat(first+List.length xs)->U(poolIndex offset)+Z.of_nat(first+List.length xs)<1099511627776->
 PoolLimbSlice m offset first xs->
 natMadModel fuel m offset length multiplier carry(W(Z.of_nat first))(poolTier offset)(poolIndex offset)=Some(value,final)->
 exists ys,madWords xs multiplier carry=(ys,value) /\PoolLimbSlice final offset first ys /\
 forall j,(j<first)%nat->poolRead final(add offset(W(Z.of_nat j)))=poolRead m(add offset(W(Z.of_nat j))).
Proof.
 induction xs as[|x xs IH];intros fuel m offset length multiplier carry first value final Length Fits Slice Model;
 destruct fuel as[|fuel];try discriminate;
 assert(First:U(W(Z.of_nat first))=Z.of_nat first)by(apply word_constant_value;pose proof(pool_index_bound offset);unfold wordModulus;lia).
 - cbn[natMadModel]in Model;rewrite(proj2(Z.ltb_ge _ _))in Model by(rewrite First,Length;cbn[List.length];rewrite Nat.add_0_r;lia).
   injection Model as Value Final;subst value final;exists[];split;[reflexivity|split;[intros j Impossible;cbn[List.length]in Impossible;lia|intros;reflexivity]].
 - cbn[natMadModel]in Model;rewrite(proj2(Z.ltb_lt _ _))in Model by(rewrite First,Length;cbn[List.length];lia).
   destruct(natMadNext m offset multiplier carry(W(Z.of_nat first))(poolTier offset)(poolIndex offset))as[[next after]|]eqn:Next;[|discriminate].
   destruct(nat_mad_next_slice m offset multiplier carry first x xs next after Fits Slice Next)as(Carry & Tail & Head & Prefix);subst next.
   rewrite add_word_nat_next in Model.
   assert(NextLength:U length=Z.of_nat(Datatypes.S first+List.length xs))by(rewrite Length;cbn[List.length];f_equal;lia).
   assert(NextFits:U(poolIndex offset)+Z.of_nat(Datatypes.S first+List.length xs)<1099511627776)by(cbn[List.length]in Fits;replace(Datatypes.S first+List.length xs)%nat with(first+Datatypes.S(List.length xs))%nat by lia;exact Fits).
   destruct(IH fuel after offset length multiplier(madCarry x multiplier carry)(Datatypes.S first)value final NextLength NextFits Tail Model)
   as(ys & Words & Output & Earlier).
   exists(madLow x multiplier carry::ys);split;[cbn[madWords];rewrite Words;reflexivity|split].
   + intros j Inside;destruct j as[|j].
     * rewrite Nat.add_0_r;cbn[nth];rewrite(Earlier first ltac:(lia));exact Head.
     * cbn[nth];replace(first+Datatypes.S j)%nat with(Datatypes.S first+j)%nat by lia;apply Output;cbn[List.length]in Inside;lia.
   + intros j Before;rewrite(Earlier j ltac:(lia));apply Prefix;exact Before.
Qed.
End AguaLFrontNatMadPhysical.
Print Assumptions AguaLFrontNatMadPhysical.nat_mad_physical.
