(** Whole original natural-literal allocation preserves all earlier pool
    objects and re-establishes the complete original PoolOK invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolPrefix
 AguaLFrontPoolRoom AguaLFrontPoolFinish AguaLFrontStrPutPool AguaLFrontStringWriteFrame
 AguaLFrontUniversePutRoom AguaLFrontUniversePutPool AguaLFrontDecChunkModel AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatMadPrefix
 AguaLFrontNatDecModel AguaLFrontNatDecFrame AguaLFrontNatDecRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolPrefix
 AguaLFrontPoolRoom AguaLFrontPoolFinish AguaLFrontStrPutPool AguaLFrontStringWriteFrame
 AguaLFrontUniversePutRoom AguaLFrontUniversePutPool AguaLFrontDecChunkModel AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatMadPrefix
 AguaLFrontNatDecModel AguaLFrontNatDecFrame AguaLFrontNatDecRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecPool.
Local Opaque U W add poolTier poolIndex poolRead.
Theorem nat_dec_append_prefix m offset count carry next final:
 U offset<2199023255552->PoolSmall m->PoolRoom m offset count->
 natDecAppendModel m(poolTier offset)(poolIndex offset)count carry=Some(next,final)->PoolPrefixAgree m final offset.
Proof.
 intros Top Small Room;unfold natDecAppendModel;destruct(eqb _ _);[|destruct(_<=?_);[discriminate|destruct(bound _ _);[|discriminate]]];
 intro Run;injection Run as Next Final;subst final;[apply pool_prefix_reflexive|apply universe_put_cell_prefix;assumption].
Qed.
Theorem nat_dec_next_prefix fuel m offset count cursor ending next cursor' final:
 U offset<2199023255552->PoolSmall m->PoolRoom m offset count->
 natDecNext fuel m offset count cursor ending(poolTier offset)(poolIndex offset)=Some(next,cursor',final)->PoolPrefixAgree m final offset.
Proof.
 intros Top Small Room;unfold natDecNext,natDecCalculateModel;destruct(decChunkModel _ _ _ _ _ _ _)as[[chunk power]|];[|discriminate].
 destruct(natMadModel _ _ _ _ _ _ _ _ _)as[[carry after]|]eqn:Mad;[|discriminate].
 destruct(natDecAppendModel _ _ _ _ _)as[[size result]|]eqn:Append;[|discriminate].
 intro Run;injection Run as Next Cursor Final;subst final.
 pose proof(proj1(nat_mad_model_frame _ _ _ _ _ _ _ _ _ _ _ Mad))as Frame.
 eapply pool_prefix_transitive;[eapply nat_mad_model_prefix;[exact Top|exact Small|exact Room|exact Mad]|].
 eapply nat_dec_append_prefix;[exact Top|eapply pool_small_string_frame;[exact Frame|exact Small]|eapply pool_room_string_frame;[exact Frame|exact Room]|exact Append].
Qed.
Theorem nat_dec_loop_prefix fuel m offset count cursor ending next final:
 U offset<2199023255552->PoolSmall m->PoolRoom m offset count->
 natDecLoopModel fuel m offset count cursor ending(poolTier offset)(poolIndex offset)=Some(next,final)->PoolPrefixAgree m final offset.
Proof.
 revert m count cursor next final;induction fuel as[|fuel IH];intros m count cursor next final Top Small Room Run;[discriminate|].
 cbn[natDecLoopModel]in Run;destruct(U cursor<?U ending);[|injection Run as Next Final;subst final;apply pool_prefix_reflexive].
 destruct(natDecNext _ _ _ _ _ _ _ _)as[[[size cursor']after]|]eqn:Next;[|discriminate].
 pose proof(nat_dec_next_frame _ _ _ _ _ _ _ _ _ _ _ Next)as Frame.
 eapply pool_prefix_transitive;[eapply nat_dec_next_prefix;[exact Top|exact Small|exact Room|exact Next]|].
 eapply IH;[exact Top|eapply pool_small_string_frame;[exact Frame|exact Small]|eapply nat_dec_next_room;[exact Small|exact Room|exact Next]|exact Run].
Qed.
Theorem nat_dec_model_pool fuel m start ending values final:
 PoolOK m->natDecModel fuel m start ending=Some(values,final)->
 PoolOK final /\PoolPrefixAgree m final(poolTop m) /\exists count,values=[poolTop m;count] /\poolTop final=add(poolTop m)count.
Proof.
 intros OK Model;pose proof(nat_dec_model_frame fuel m start ending values final Model)as Frame.
 unfold natDecModel in Model;destruct(getZ(words m(tier0 1))(U(W 0)))as[offset|]eqn:Read;[|discriminate].
 assert(Offset:offset=poolTop m)by(unfold poolTop,readWord,getD;rewrite Read;reflexivity);subst offset.
 destruct(_<?_);[discriminate|];destruct(natDecLoopModel _ _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 unfold natDecFinishModel in Model;destruct(bound _ _)eqn:Bound;[|discriminate].
 injection Model as Values Final;subst values final.
 pose proof(nat_dec_loop_prefix _ _ _ _ _ _ _ _ (pool_ok_top _ OK)(pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as Prefix.
 pose proof(nat_dec_loop_room _ _ _ _ _ _ _ _ (pool_ok_small _ OK)(pool_room_initial _ OK)Loop)as Room.
 assert(Frontier:poolTop(set64 after(tier0 1)(W 0)(add(poolTop m)count))=add(poolTop m)count)by(unfold poolTop;apply read_word_here;exact Bound).
 split;[|split;[intros address Before;rewrite pool_read_control;apply Prefix;exact Before|exists count;auto]].
 apply(pool_ok_append m _ count OK Frame Frontier).
 unfold PoolRoom in Room.
 pose proof(nat_dec_loop_frame _ _ _ _ _ _ _ _ _ _ Loop)as LoopFrame;rewrite(string_frame_sizes _ _ LoopFrame)in Room;exact Room.
Qed.
End AguaLFrontNatDecPool.
Print Assumptions AguaLFrontNatDecPool.nat_dec_model_pool.
