(** Successful source carry appends preserve the selected pool capacity.
    This derives every nat_mad nonwrapping slice bound from the initial pool. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaPool AguaLFrontPoolRoom AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutRoom AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontDecChunkModel AguaLFrontNatDecModel AguaLFrontNatDecFrame.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaPool AguaLFrontPoolRoom AguaLFrontStringWriteFrame
 AguaLFrontUniversePutModel AguaLFrontUniversePutRoom AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontDecChunkModel AguaLFrontNatDecModel AguaLFrontNatDecFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecRoom.
Local Opaque U W add poolTier poolIndex.
Theorem pool_room_string_frame m final top count:StringWriteFrame m final->PoolRoom m top count->PoolRoom final top count.
Proof. intros Frame Room;unfold PoolRoom in *;rewrite(string_frame_sizes _ _ Frame);exact Room. Qed.
Theorem nat_dec_append_room m offset count carry next final:
 PoolSmall m->PoolRoom m offset count->
 natDecAppendModel m(poolTier offset)(poolIndex offset)count carry=Some(next,final)->
 PoolRoom final offset next.
Proof.
 intros Small Room Run;unfold natDecAppendModel in Run;destruct(eqb carry(W 0))eqn:Zero.
 - injection Run as Next Final;subst next final;exact Room.
 - assert(Append:universePutAppendModel m(poolTier offset)(poolIndex offset)(W 0)count carry=Some(UniversePutMore(W 0)next final)).
   { unfold universePutAppendModel;destruct(_<=?_);[discriminate|];destruct(bound _ _);[|discriminate].
     injection Run as Next Final;subst next final;reflexivity. }
   destruct(universe_put_append_room m offset(W 0)count carry _ Small Room Append)as[after[Next[Count After]]].
   injection Next as Next Final;subst next final;exact After.
Qed.
Theorem nat_dec_next_room fuel m offset count cursor ending next cursor' final:
 PoolSmall m->PoolRoom m offset count->
 natDecNext fuel m offset count cursor ending(poolTier offset)(poolIndex offset)=Some(next,cursor',final)->PoolRoom final offset next.
Proof.
 intros Small Room;unfold natDecNext,natDecCalculateModel;destruct(decChunkModel _ _ _ _ _ _ _)as[[chunk power]|];[|discriminate].
 destruct(natMadModel _ _ _ _ _ _ _ _ _)as[[carry after]|]eqn:Mad;[|discriminate].
 destruct(natDecAppendModel _ _ _ _ _)as[[size result]|]eqn:Append;[|discriminate].
 intro Run;injection Run as Next Cursor Final;subst next final.
 pose proof(proj1(nat_mad_model_frame _ _ _ _ _ _ _ _ _ _ _ Mad))as Frame.
 apply(nat_dec_append_room _ _ _ _ _ _ (pool_small_string_frame _ _ Frame Small)(pool_room_string_frame _ _ _ _ Frame Room)Append).
Qed.
Theorem nat_dec_loop_room fuel m offset count cursor ending next final:
 PoolSmall m->PoolRoom m offset count->
 natDecLoopModel fuel m offset count cursor ending(poolTier offset)(poolIndex offset)=Some(next,final)->PoolRoom final offset next.
Proof.
 revert m count cursor next final;induction fuel as[|fuel IH];intros m count cursor next final Small Room Run;[discriminate|].
 cbn[natDecLoopModel]in Run;destruct(U cursor<?U ending);[|injection Run as Next Final;subst next final;exact Room].
 destruct(natDecNext _ _ _ _ _ _ _ _)as[[[size cursor']after]|]eqn:Next;[|discriminate].
 eapply IH;[eapply pool_small_string_frame;[eapply nat_dec_next_frame;exact Next|exact Small]|eapply nat_dec_next_room;[exact Small|exact Room|exact Next]|exact Run].
Qed.
End AguaLFrontNatDecRoom.
Print Assumptions AguaLFrontNatDecRoom.nat_dec_loop_room.
