(** Every exact dec_chunk multiplication of the decimal power is nonwrapping
    when the final power fits, as it does for the original 19-digit bound. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontDecChunkModel.
Import X64Words AguaLFrontDecChunkModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecChunkPower.
Local Opaque U W add mul.
Theorem dec_chunk_power fuel m start length position acc power value resultPower:
 decChunkModel fuel m start length position acc power=Some(value,resultPower)->
 forall offset count,U position=Z.of_nat offset->U length=Z.of_nat(offset+count)->
 U power*10^Z.of_nat count<wordModulus->U resultPower=U power*10^Z.of_nat count.
Proof.
 revert position acc power value resultPower;induction fuel as[|fuel IH];intros position acc power value resultPower Model offset count Position Length Bound;[discriminate|].
 cbn[decChunkModel]in Model;destruct count as[|count].
 - rewrite(proj2(Z.ltb_ge _ _))in Model by(rewrite Position,Length,Nat.add_0_r;lia).
   injection Model as Value Power;subst resultPower;change(10^Z.of_nat 0)with 1;ring.
 - rewrite(proj2(Z.ltb_lt _ _))in Model by(rewrite Position,Length;lia).
   assert(NextPosition:U(add position(W 1))=Z.of_nat(Datatypes.S offset)).
   { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;[rewrite Position;lia|pose proof(U_range length);rewrite Position;lia]. }
   assert(PowerPositive:1<=10^Z.of_nat count)by(pose proof(Z.pow_pos_nonneg 10(Z.of_nat count)ltac:(lia)ltac:(lia));lia).
   assert(NextPower:U(mul power(W 10))=U power*10).
   { rewrite mul_unsigned;change(U(W 10))with 10;apply Z.mod_small.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r in Bound by lia;pose proof(U_range power);nia. }
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite(IH _ _ _ _ _ Model(Datatypes.S offset)count);try exact NextPosition.
   + rewrite NextPower;ring.
   + rewrite Length;f_equal;lia.
   + rewrite NextPower;rewrite Nat2Z.inj_succ,Z.pow_succ_r in Bound by lia;nia.
Qed.
Theorem decimal_chunk_power_bound count:(count<=19)%nat->0<10^Z.of_nat count<wordModulus.
Proof.
 intro Short;assert(Monotone:10^Z.of_nat count<=10^19)by(apply Z.pow_le_mono_r;lia).
 assert(Size:10^19<wordModulus)by(vm_compute;reflexivity).
 pose proof(Z.pow_pos_nonneg 10(Z.of_nat count)ltac:(lia)ltac:(lia));lia.
Qed.
End AguaLFrontDecChunkPower.
Print Assumptions AguaLFrontDecChunkPower.dec_chunk_power.
