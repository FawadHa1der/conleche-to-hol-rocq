(** Each actual decimal allocator iteration multiplies the complete stored
    natural by the chunk power and adds exactly the next source digit value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLFrontPoolRoom
 AguaLFrontStringWriteFrame AguaLFrontUniversePutRoom AguaLFrontDecChunkModel AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatMadWords AguaLFrontNatMadValue
 AguaLFrontDecimalReadValue AguaLFrontNatDecModel AguaLFrontNatDecChunkValue AguaLFrontNatDecChunkSize AguaLFrontNatDecRoom AguaLFrontNatDecAppendValue.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLFrontPoolRoom
 AguaLFrontStringWriteFrame AguaLFrontUniversePutRoom AguaLFrontDecChunkModel AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatMadWords AguaLFrontNatMadValue
 AguaLFrontDecimalReadValue AguaLFrontNatDecModel AguaLFrontNatDecChunkValue AguaLFrontNatDecChunkSize AguaLFrontNatDecRoom AguaLFrontNatDecAppendValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecStepValue.
Local Opaque U W add poolTier poolIndex.
Theorem nat_dec_calculate_value fuel m offset count cursor size next cursor' final first n:
 PoolSmall m->PoolRoom m offset count->U cursor=Z.of_nat first->U size=Z.of_nat n->
 Z.of_nat(first+n)<wordModulus->(n<=19)%nat->
 (forall j,(first<=j<first+n)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57)->
 natDecCalculateModel fuel m offset count cursor size(poolTier offset)(poolIndex offset)=Some(next,cursor',final)->
 cursor'=add cursor size /\limbValueZ(poolWords final offset next)=
 limbValueZ(poolWords m offset count)*10^Z.of_nat n+decimalValue(bytes m 243)first n.
Proof.
 intros Small Room Cursor Size Fits Short Digits;unfold natDecCalculateModel.
 destruct(decChunkModel _ _ _ _ _ _ _)as[[chunk power]|]eqn:Chunk;[|discriminate].
 destruct(natMadModel _ _ _ _ _ _ _ _ _)as[[carry after]|]eqn:Mad;[|discriminate].
 destruct(natDecAppendModel _ _ _ _ _)as[[last result]|]eqn:Append;[|discriminate].
 intro Run;injection Run as Next Position Final;subst next cursor' final;split;[reflexivity|].
 destruct(dec_chunk_model_value _ _ _ _ _ _ _ _ Cursor Size Fits Short Digits Chunk)as[ChunkValue Power].
 pose proof(proj1(nat_mad_model_frame _ _ _ _ _ _ _ _ _ _ _ Mad))as Frame.
 rewrite(nat_dec_append_value _ _ _ _ _ _ (pool_small_string_frame _ _ Frame Small)(pool_room_string_frame _ _ _ _ Frame Room)Append).
 rewrite(nat_mad_model_value _ _ _ _ _ _ _ _ (pool_room_small _ _ _ Small Room)Mad),ChunkValue,Power;reflexivity.
Qed.
Theorem nat_dec_next_value fuel m offset count cursor ending next cursor' final first remaining:
 PoolSmall m->PoolRoom m offset count->U cursor=Z.of_nat first->U ending=Z.of_nat(first+remaining)->
 (forall j,(first<=j<first+remaining)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57)->
 natDecNext fuel m offset count cursor ending(poolTier offset)(poolIndex offset)=Some(next,cursor',final)->
 U cursor'=Z.of_nat(first+Nat.min 19 remaining) /\limbValueZ(poolWords final offset next)=
 limbValueZ(poolWords m offset count)*10^Z.of_nat(Nat.min 19 remaining)+decimalValue(bytes m 243)first(Nat.min 19 remaining).
Proof.
 intros Small Room Cursor Ending Digits Run.
 destruct(nat_dec_chunk_size cursor ending first remaining Cursor Ending)as[Size Advanced].
 pose proof(Nat.le_min_r 19 remaining)as Limit;pose proof(Nat.le_min_l 19 remaining)as Short.
 assert(Fits:Z.of_nat(first+Nat.min 19 remaining)<wordModulus)by(pose proof(U_range ending);rewrite Ending in *;lia).
 destruct(nat_dec_calculate_value fuel m offset count cursor(natDecChunkLength cursor ending)next cursor' final first(Nat.min 19 remaining)
 Small Room Cursor Size Fits Short ltac:(intros j Inside;apply Digits;lia)Run)as[Next Value].
 split;[now rewrite Next|exact Value].
Qed.
End AguaLFrontNatDecStepValue.
Print Assumptions AguaLFrontNatDecStepValue.nat_dec_next_value.
