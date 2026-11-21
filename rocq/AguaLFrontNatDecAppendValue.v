(** The checked physical nat_dec carry append realizes the high radix limb.
    Existing pool words and their exact arbitrary-precision value are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia Ring.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLFrontPoolRoom AguaLFrontUniversePutModel AguaLFrontUniversePutValues AguaLFrontNatPoolSlice
 AguaLFrontNatMadWords AguaLFrontNatLimbAppend AguaLFrontNatDecModel.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLFrontPoolRoom AguaLFrontUniversePutModel AguaLFrontUniversePutValues AguaLFrontNatPoolSlice
 AguaLFrontNatMadWords AguaLFrontNatLimbAppend AguaLFrontNatDecModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecAppendValue.
Local Opaque U W add poolTier poolIndex.
Theorem nat_dec_append_value m offset count carry next final:
 PoolSmall m->PoolRoom m offset count->
 natDecAppendModel m(poolTier offset)(poolIndex offset)count carry=Some(next,final)->
 limbValueZ(poolWords final offset next)=limbValueZ(poolWords m offset count)+wordModulus^(U count)*U carry.
Proof.
 intros Small Room Run;unfold natDecAppendModel in Run;destruct(eqb carry(W 0))eqn:Zero.
 - apply eqb_spec in Zero;subst carry;injection Run as Next Final;subst next final.
   change(U(W 0))with 0;ring.
 - assert(Append:universePutAppendModel m(poolTier offset)(poolIndex offset)(W 0)count carry=Some(UniversePutMore(W 0)next final)).
   { unfold universePutAppendModel;destruct(_<=?_);[discriminate|];destruct(bound _ _);[|discriminate].
     injection Run as Next Final;subst next final;reflexivity. }
   set(xs:=poolWords m offset count).
   assert(Length:U count=Z.of_nat(List.length xs))by(unfold xs;rewrite pool_words_length,Z2Nat.id;[reflexivity|pose proof(U_range count);lia]).
   assert(Values:PoolValues m offset xs)by(exact(pool_words_slice m offset count)).
   destruct(universe_put_append_values m offset(W 0)count carry(UniversePutMore(W 0)next final)xs Small Room Length Values Append)
   as[after[Next Output]].
   injection Next as Next Final;subst next final.
   assert(NextLength:U(add count(W 1))=Z.of_nat(List.length(xs++[carry]))).
   { pose proof(pool_room_small m offset count Small Room)as Fits;rewrite length_app;cbn[List.length];rewrite add_unsigned;change(U(W 1))with 1.
     rewrite Z.mod_small;[rewrite Length,Nat2Z.inj_add;reflexivity|pose proof(U_range count);pose proof(U_range(poolIndex offset));unfold wordModulus;lia]. }
   rewrite(pool_values_words after offset(add count(W 1))(xs++[carry])NextLength Output),limb_value_append_one,<-Length;reflexivity.
Qed.
End AguaLFrontNatDecAppendValue.
Print Assumptions AguaLFrontNatDecAppendValue.nat_dec_append_value.
