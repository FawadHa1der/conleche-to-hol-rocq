(** The actual capacity guard prevents parameter-count and address wrapping,
    starting from the initialized vector's physical count/capacity invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLFrontDeclMemoryFrame
 AguaLFrontParamPutModel AguaLFrontParamPutFrame.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLFrontDeclMemoryFrame
 AguaLFrontParamPutModel AguaLFrontParamPutFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutRoom.
Definition ParamSmall m:=Z.of_nat(List.length(words m(tier0 68)))<wordModulus.
Definition ParamRoom m base count:=1+U base+U count<=Z.of_nat(List.length(words m(tier0 68))).
Definition ParamReady m:=ParamSmall m /\U(readWord m(tier0 68)(W 0))<Z.of_nat(List.length(words m(tier0 68))).
Definition paramAddress base count:=add(add(W 1)base)count.
Local Opaque U W add.
Theorem param_address_unsigned m base count:ParamSmall m->ParamRoom m base count->
 U(paramAddress base count)=1+U base+U count.
Proof.
 intros Small Room;unfold ParamSmall in Small;unfold ParamRoom in Room;pose proof(U_range base);pose proof(U_range count).
 unfold paramAddress;rewrite !add_unsigned;change(U(W 1))with 1.
 rewrite(Z.mod_small(1+U base)wordModulus)by lia;apply Z.mod_small;lia.
Qed.
Theorem param_small_frame m final:ParamWriteFrame m final->ParamSmall m->ParamSmall final.
Proof. intros Frame Small;unfold ParamSmall in *;rewrite(decl_sizes _ _(param_decl_frame _ _ Frame));exact Small. Qed.
Theorem param_put_append_room m base cursor count value next:
 ParamSmall m->ParamRoom m base count->paramPutAppendModel m base cursor count value=Some next->
 exists final,next=ParamPutMore cursor(add count(W 1))final /\U(add count(W 1))=U count+1 /\ParamRoom final base(add count(W 1)).
Proof.
 intros Small Room Run;pose proof(param_address_unsigned m base count Small Room)as Index.
 unfold paramPutAppendModel in Run;change(add(add(W 1)base)count)with(paramAddress base count)in Run.
 destruct(U(len64 m(tier0 68))<=?U(paramAddress base count))eqn:Capacity;[discriminate|].
 destruct(bound(paramAddress base count)(words m(tier0 68)))eqn:Write;[|discriminate].
 injection Run as Same;subst next;apply Z.leb_gt in Capacity;rewrite Index in Capacity.
 assert(Length:U(len64 m(tier0 68))=Z.of_nat(List.length(words m(tier0 68)))).
 { unfold len64;rewrite U_W;apply Z.mod_small;unfold ParamSmall in Small;lia. }
 rewrite Length in Capacity;unfold ParamSmall in Small;unfold ParamRoom in Room.
 assert(Count:U(add count(W 1))=U count+1).
 { rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range base);pose proof(U_range count);lia. }
 eexists;split;[reflexivity|split;[exact Count|unfold ParamRoom;rewrite size_set64,Count;lia]].
Qed.
Definition ParamPutRoom base next:=match next with
 |ParamPutDone count after|ParamPutMore _ count after=>ParamRoom after base count end.
Theorem param_put_next_room m base cursor count next:
 ParamSmall m->ParamRoom m base count->paramPutNext m base cursor count=Some next->ParamPutRoom base next.
Proof.
 intros Small Room Run;unfold paramPutNext,paramPutNumberModel,paramPutFinishModel in Run.
 repeat match type of Run with
 |context[if ?b then _ else _]=>destruct b eqn:?;try discriminate
 |context[match ?o with Some _=>_ |None=>_ end]=>destruct o eqn:?;try discriminate end.
 all:try(injection Run as Next;subst next;cbn[ParamPutRoom];unfold ParamRoom;rewrite size_set64;exact Room).
 all:try(injection Run as Next;subst next;exact Room).
 all:destruct(param_put_append_room m base _ count _ next Small Room Run)as[after[Next[Count After]]];subst next;exact After.
Qed.
Theorem param_put_fuel_room fuel m base cursor count returned final:
 ParamSmall m->ParamRoom m base count->paramPutFuel fuel m base cursor count=Some(returned,final)->ParamRoom final base returned.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Small Room Run;[discriminate|].
 cbn[paramPutFuel]in Run;destruct(paramPutNext m base cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(param_put_next_room m base cursor count next Small Room Next)as After.
 pose proof(param_put_next_frame m base cursor count next Next)as Frame.
 destruct next as[done after|cursor' count' after];cbn[ParamPutRoom]in After.
 - injection Run as Count Final;subst returned final;exact After.
 - eapply IH;[eapply param_small_frame;[exact Frame|exact Small]|exact After|exact Run].
Qed.
End AguaLFrontParamPutRoom.
Print Assumptions AguaLFrontParamPutRoom.param_put_fuel_room.
