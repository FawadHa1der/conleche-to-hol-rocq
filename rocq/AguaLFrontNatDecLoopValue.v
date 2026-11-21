(** Complete source digit consumption: every terminating actual decimal
    loop stores exactly the accumulated arbitrary-precision decimal value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia Ring.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLFrontPoolRoom
 AguaLFrontStringWriteFrame AguaLFrontUniversePutRoom AguaLFrontNatMadWords AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals
 AguaLFrontNatDecModel AguaLFrontNatDecFrame AguaLFrontNatDecRoom AguaLFrontNatDecStepValue.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLFrontPoolRoom
 AguaLFrontStringWriteFrame AguaLFrontUniversePutRoom AguaLFrontNatMadWords AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals
 AguaLFrontNatDecModel AguaLFrontNatDecFrame AguaLFrontNatDecRoom AguaLFrontNatDecStepValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecLoopValue.
Local Opaque U W add poolTier poolIndex.
Theorem nat_dec_loop_value fuel m offset count cursor ending next final first remaining:
 PoolSmall m->PoolRoom m offset count->U cursor=Z.of_nat first->U ending=Z.of_nat(first+remaining)->
 (forall j,(first<=j<first+remaining)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57)->
 natDecLoopModel fuel m offset count cursor ending(poolTier offset)(poolIndex offset)=Some(next,final)->
 limbValueZ(poolWords final offset next)=limbValueZ(poolWords m offset count)*10^Z.of_nat remaining+decimalValue(bytes m 243)first remaining.
Proof.
 revert m count cursor next final first remaining;induction fuel as[|fuel IH];intros m count cursor next final first remaining Small Room Cursor Ending Digits Run;[discriminate|].
 cbn[natDecLoopModel]in Run;destruct(U cursor<?U ending)eqn:More.
 - destruct(natDecNext _ _ _ _ _ _ _ _)as[[[size cursor']after]|]eqn:Next;[|discriminate].
   destruct(nat_dec_next_value fuel m offset count cursor ending size cursor' after first remaining Small Room Cursor Ending Digits Next)as[Advanced Value].
   pose proof(nat_dec_next_frame _ _ _ _ _ _ _ _ _ _ _ Next)as Frame.
   pose proof(nat_dec_next_room _ _ _ _ _ _ _ _ _ Small Room Next)as Room'.
   set(k:=Nat.min 19 remaining)in *.
   assert(Limit:(k<=remaining)%nat)by(apply Nat.le_min_r).
   assert(End':U ending=Z.of_nat(first+k+(remaining-k)))by(rewrite Ending;f_equal;lia).
   assert(Digits':forall j,(first+k<=j<first+k+(remaining-k))%nat->48<=UB(nth j(bytes after 243)(B 0))<=57).
   { intros j Inside;rewrite(string_frame_bytes _ _ Frame);apply Digits;lia. }
   rewrite(IH after size cursor' next final(first+k)%nat(remaining-k)%nat
    (pool_small_string_frame _ _ Frame Small)Room' Advanced End' Digits' Run),Value,(string_frame_bytes _ _ Frame).
   assert(Decimal:decimalValue(bytes m 243)first remaining=
    decimalValue(bytes m 243)first k*10^Z.of_nat(remaining-k)+decimalValue(bytes m 243)(first+k)(remaining-k)).
   { replace remaining with(k+(remaining-k))%nat at 1 by lia;apply decimal_value_add. }
   assert(Power:10^Z.of_nat remaining=10^Z.of_nat k*10^Z.of_nat(remaining-k)).
   { replace(Z.of_nat remaining)with(Z.of_nat k+Z.of_nat(remaining-k))by lia;apply Z.pow_add_r;lia. }
   rewrite Decimal,Power;ring.
 - apply Z.ltb_ge in More;assert(Remaining:remaining=0%nat)by(rewrite Cursor,Ending,Nat2Z.inj_add in More;lia);subst remaining.
   injection Run as Next Final;subst next final;cbn[decimalValue];change(10^Z.of_nat 0)with 1;ring.
Qed.
End AguaLFrontNatDecLoopValue.
Print Assumptions AguaLFrontNatDecLoopValue.nat_dec_loop_value.
