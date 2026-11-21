(** The complete checked decimal allocator returns a physical pool slice
    whose arbitrary-precision value is exactly the original input digits. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRelation
 AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontNatMadWords AguaLFrontDecimalReadValue AguaLFrontNatDecModel AguaLFrontNatDecLoopValue
 AguaLFrontNatLiteralArithmeticCode AguaLFrontNatDecCode AguaLFrontNatDecInvoke.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRelation
 AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontNatMadWords AguaLFrontDecimalReadValue AguaLFrontNatDecModel AguaLFrontNatDecLoopValue
 AguaLFrontNatLiteralArithmeticCode AguaLFrontNatDecCode AguaLFrontNatDecInvoke.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecValue.
Local Opaque U W add poolTier poolIndex.
Theorem pool_words_control m value offset count:poolWords(set64 m(tier0 1)(W 0)value)offset count=poolWords m offset count.
Proof. apply pool_words_arrays_frame;apply words_set64_other;discriminate. Qed.
Theorem nat_dec_model_value fuel m start ending values final first n:
 PoolOK m->U start=Z.of_nat first->U ending=Z.of_nat(first+n)->
 (forall j,(first<=j<first+n)%nat->48<=UB(nth j(bytes m 243)(B 0))<=57)->
 natDecModel fuel m start ending=Some(values,final)->
 exists count,values=[poolTop m;count] /\limbValueZ(poolWords final(poolTop m)count)=decimalValue(bytes m 243)first n.
Proof.
 intros OK Start Ending Digits;unfold natDecModel.
 destruct(getZ(words m(tier0 1))(U(W 0)))as[offset|]eqn:Read;[|discriminate].
 assert(Offset:offset=poolTop m)by(unfold poolTop,readWord,getD;rewrite Read;reflexivity);subst offset.
 destruct(_<?_);[discriminate|].
 destruct(natDecLoopModel _ _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 unfold natDecFinishModel;destruct(bound _ _);[|discriminate].
 intro Run;injection Run as Values Final;subst values final.
 exists count;split;[reflexivity|rewrite pool_words_control].
 pose proof(nat_dec_loop_value fuel m(poolTop m)(W 0)start ending count after first n
 (pool_ok_small _ OK)(pool_room_initial _ OK)Start Ending Digits Loop)as Value.
 change(limbValueZ(poolWords m(poolTop m)(W 0)))with 0 in Value;rewrite Z.mul_0_l,Z.add_0_l in Value;exact Value.
Qed.
Theorem nat_dec_invoke_value p name chunkName madName fuel s start ending values final first n:
 lookup p name=Some(exactNatDec chunkName madName)->lookup p chunkName=Some exactDecChunk->lookup p madName=Some exactNatMad->
 PoolOK(heap s)->U start=Z.of_nat first->U ending=Z.of_nat(first+n)->
 (forall j,(first<=j<first+n)%nat->48<=UB(nth j(bytes(heap s)243)(B 0))<=57)->
 invoke p(exec p fuel)name[start;ending]s=Ok(values,final)->
 locals final=locals s /\exists count,values=[poolTop(heap s);count] /\
 limbValueZ(poolWords(heap final)(poolTop(heap s))count)=decimalValue(bytes(heap s)243)first n.
Proof.
 intros Lookup Chunk Mad OK Start Ending Digits Run.
 destruct(nat_dec_invoke p name chunkName madName fuel s start ending values final Lookup Chunk Mad Run)as[Locals Model].
 split;[exact Locals|eapply nat_dec_model_value;[exact OK|exact Start|exact Ending|exact Digits|exact Model]].
Qed.
End AguaLFrontNatDecValue.
Print Assumptions AguaLFrontNatDecValue.nat_dec_invoke_value.
