(** Loading a new declaration's parameters preserves every parameter word
    previously allocated by earlier declarations. No old slice is overwritten. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamReadModel.
Import X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamReadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutPrefix.
Definition ParamPrefix m final base:=forall i,0<U i<=U base->
 readWord final(tier0 68)i=readWord m(tier0 68)i.
Local Opaque U W add paramReadNext.
Theorem param_put_next_prefix m base cursor count next:
 ParamSmall m->ParamRoom m base count->paramPutNext m base cursor count=Some next->
 match next with ParamPutDone _ final|ParamPutMore _ _ final=>ParamPrefix m final base end.
Proof.
 intros Small Room Run;rewrite param_put_read_step in Run.
 destruct(paramReadNext m cursor)as[[|ending|ending id value]|]eqn:Read;cbn[paramPutFromRead]in Run;try discriminate.
 - unfold paramPutFinishModel in Run;destruct(bound(W 0)(words m(tier0 68)));[|discriminate].
   injection Run as Same;subst next;intros i Inside;apply read_word_set64_index.
   intro Same;apply(f_equal U)in Same;change(U(W 0))with 0 in Same;lia.
 - injection Run as Same;subst next;intros i Inside;reflexivity.
 - unfold paramPutAppendModel in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate end.
   injection Run as Same;subst next;intros i Inside;apply read_word_set64_index.
   intro Same;apply(f_equal U)in Same;change(add(add(W 1)base)count)with(paramAddress base count)in Same.
   rewrite(param_address_unsigned m base count Small Room)in Same;pose proof(U_range count);lia.
Qed.
Theorem param_put_fuel_prefix fuel m base cursor count returned final:
 ParamSmall m->ParamRoom m base count->paramPutFuel fuel m base cursor count=Some(returned,final)->ParamPrefix m final base.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Small Room Run;[discriminate|].
 cbn[paramPutFuel]in Run;destruct(paramPutNext m base cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(param_put_next_prefix m base cursor count next Small Room Next)as Prefix.
 pose proof(param_put_next_room m base cursor count next Small Room Next)as After.
 pose proof(param_put_next_frame m base cursor count next Next)as Frame.
 destruct next as[result after|cursor' count' after].
 - injection Run as Count Final;subst returned final;exact Prefix.
 - pose proof(IH after cursor' count' returned final(param_small_frame _ _ Frame Small)After Run)as Tail.
   intros i Inside;rewrite(Tail i Inside);apply Prefix;exact Inside.
Qed.
Theorem param_put_model_prefix fuel m start values final:
 ParamReady m->paramPutModel fuel m start=Some(values,final)->ParamPrefix m final(readWord m(tier0 68)(W 0)).
Proof.
 intros[Small Ready]Run;unfold paramPutModel in Run;destruct(eqb(len64 m(tier0 68))(W 0));[discriminate|].
 destruct(ld64 m(tier0 68)(W 0))as[base|error]eqn:Base;[|discriminate].
 pose proof(front_id_ld64 m(tier0 68)(W 0)base Base)as Header;rewrite Header in Ready|-*.
 destruct(paramPutFuel fuel m base(add start(W 1))(W 0))as[[count after]|]eqn:Loop;[|discriminate].
 injection Run as Values Final;subst values final;eapply param_put_fuel_prefix;[exact Small| |exact Loop].
 unfold ParamRoom;change(U(W 0))with 0;lia.
Qed.
End AguaLFrontParamPutPrefix.
Print Assumptions AguaLFrontParamPutPrefix.param_put_model_prefix.
