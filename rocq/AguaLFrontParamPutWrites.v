(** Exact successful lp_put finish and one-handle append. Both checked
    writes remain in the model, including modular counter arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontParamPutCode AguaLFrontParamPutModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontParamPutCode AguaLFrontParamPutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutWrites.
Definition ParamPutResult s signal final next:=match next with
 |ParamPutDone count after=>signal=Returned[locals s 2;count] /\heap final=after
 |ParamPutMore cursor count after=>signal=Normal /\heap final=after /\locals final 1=cursor /\locals final 3=count end.
Definition ParamPutKeep s final:=forall j,In j[0%nat;2%nat]->locals final j=locals s j.
Local Opaque U W add.
Theorem param_put_finish p k s signal final:
 step p k paramPutFinish s=Ok(signal,final)->
 paramPutFinishModel(heap s)(locals s 2)(locals s 3)=Some(ParamPutDone(locals s 3)(heap final)) /\
 signal=Returned[locals s 2;locals s 3] /\ParamPutKeep s final.
Proof.
 intro Run;cbn[paramPutFinish step evalArgs evalE evalBin bind]in Run.
 destruct(bound(W 0)(words(heap s)(tier0 68)))eqn:Room;cbn[bind]in Run;[|discriminate].
 injection Run as Signal Output;subst signal final;unfold paramPutFinishModel;rewrite Room.
 repeat split;try reflexivity;unfold ParamPutKeep;intros;reflexivity.
Qed.
Theorem param_put_append p k s signal final:
 step p k paramPutAppend s=Ok(signal,final)->
 exists next,paramPutAppendModel(heap s)(locals s 2)(locals s 5)(locals s 3)(locals s 7)=Some next /\
 ParamPutResult s signal final next /\ParamPutKeep s final.
Proof.
 intro Run;cbn[paramPutAppend paramPutAddress step evalArgs evalC evalCmp evalE evalBin bind]in Run.
 destruct(U(len64(heap s)(tier0 68))<=?U(add(add(W 1)(locals s 2))(locals s 3)))eqn:Room;
 cbn[step evalE evalBin bind]in Run;[discriminate|].
 destruct(bound(add(add(W 1)(locals s 2))(locals s 3))(words(heap s)(tier0 68)))eqn:Write;
 cbn[bind step evalE evalBin setHeap setLoc heap locals Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Output;subst signal final.
 eexists;split;[unfold paramPutAppendModel;rewrite Room,Write;reflexivity|].
 split;[repeat split;reflexivity|].
 intros j InJ;cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
Qed.
End AguaLFrontParamPutWrites.
Print Assumptions AguaLFrontParamPutWrites.param_put_finish.
Print Assumptions AguaLFrontParamPutWrites.param_put_append.
