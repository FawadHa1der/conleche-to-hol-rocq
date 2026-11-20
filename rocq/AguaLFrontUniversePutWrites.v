(** Exact successful ls_put finish and one-handle append. Both checked
    writes remain in the model, including modular counter arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutWrites.
Definition UniversePutResult s signal final next:=match next with
 |UniversePutDone count after=>signal=Returned[locals s 2;count] /\heap final=after
 |UniversePutMore cursor count after=>signal=Normal /\heap final=after /\locals final 1=cursor /\locals final 3=count end.
Definition UniversePutKeep s final:=forall j,In j[0%nat;2%nat;8%nat;9%nat]->locals final j=locals s j.
Local Opaque U W add.
Theorem universe_put_finish p k s signal final:
 step p k universePutFinish s=Ok(signal,final)->
 universePutFinishModel(heap s)(locals s 2)(locals s 3)=Some(UniversePutDone(locals s 3)(heap final)) /\
 signal=Returned[locals s 2;locals s 3] /\UniversePutKeep s final.
Proof.
 intro Run;cbn[universePutFinish step evalArgs evalE evalBin bind]in Run.
 destruct(bound(W 0)(words(heap s)(tier0 1)))eqn:Room;cbn[bind]in Run;[|discriminate].
 injection Run as Signal Output;subst signal final;unfold universePutFinishModel;rewrite Room.
 repeat split;try reflexivity;unfold UniversePutKeep;intros;reflexivity.
Qed.
Theorem universe_put_append p k s signal final:
 step p k universePutAppend s=Ok(signal,final)->
 exists next,universePutAppendModel(heap s)(locals s 8)(locals s 9)(locals s 5)(locals s 3)(locals s 7)=Some next /\
 UniversePutResult s signal final next /\UniversePutKeep s final.
Proof.
 intro Run;cbn[universePutAppend step evalArgs evalC evalCmp evalE evalBin bind]in Run.
 destruct(U(len64(heap s)(tierA 0(locals s 8)))<=?U(add(locals s 9)(locals s 3)))eqn:Room;
 cbn[step evalE evalBin bind]in Run;[discriminate|].
 destruct(bound(add(locals s 9)(locals s 3))(words(heap s)(tierA 0(locals s 8))))eqn:Write;
 cbn[bind step evalE evalBin setHeap setLoc heap locals Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Output;subst signal final.
 eexists;split;[unfold universePutAppendModel;rewrite Room,Write;reflexivity|].
 split;[repeat split;reflexivity|].
 intros j InJ;cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
Qed.
End AguaLFrontUniversePutWrites.
Print Assumptions AguaLFrontUniversePutWrites.universe_put_finish.
Print Assumptions AguaLFrontUniversePutWrites.universe_put_append.
