(** The original parameter loader changes only its physical vector array;
    in particular every existing declaration row and row count is untouched. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaWriteRecord AguaLFrontIdLookup AguaLFrontParamPutModel.
Import X64Words AguaL AguaLArenaWriteRecord AguaLFrontIdLookup AguaLFrontParamPutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamArrayFrame.
Definition ParamArrayFrame m final:=forall a,a<>tier0 68->words final a=words m a.
Lemma param_array_refl m:ParamArrayFrame m m.
Proof. intros a Other;reflexivity. Qed.
Lemma param_array_trans a b c:ParamArrayFrame a b->ParamArrayFrame b c->ParamArrayFrame a c.
Proof. intros First Second array Other;rewrite Second,First by exact Other;reflexivity. Qed.
Lemma param_array_write m i value:ParamArrayFrame m(set64 m(tier0 68)i value).
Proof. intros a Other;apply words_set64_other;exact Other. Qed.
Local Opaque U W add frontIdLookup.
Theorem param_put_next_array_frame m base cursor count next:
 paramPutNext m base cursor count=Some next->
 match next with ParamPutDone _ final|ParamPutMore _ _ final=>ParamArrayFrame m final end.
Proof.
 unfold paramPutNext,paramPutNumberModel,paramPutAppendModel,paramPutFinishModel.
 repeat match goal with
 | |-context[if ?b then _ else _]=>destruct b
 | |-context[match frontIdLookup ?a ?c ?schema ?m ?i with _=>_ end]=>destruct(frontIdLookup a c schema m i)
 end;try discriminate;
 intro Run;injection Run as Same;subst next;apply param_array_write||apply param_array_refl.
Qed.
Theorem param_put_fuel_array_frame fuel m base cursor count returned final:
 paramPutFuel fuel m base cursor count=Some(returned,final)->ParamArrayFrame m final.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Run;[discriminate|].
 cbn[paramPutFuel]in Run;destruct(paramPutNext m base cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(param_put_next_array_frame m base cursor count next Next)as Frame.
 destruct next as[result after|next result after].
 - injection Run as Count Final;subst returned final;exact Frame.
 - eapply param_array_trans;[exact Frame|eapply IH;exact Run].
Qed.
Theorem param_put_model_array_frame fuel m start values final:
 paramPutModel fuel m start=Some(values,final)->ParamArrayFrame m final.
Proof.
 unfold paramPutModel;destruct(eqb(len64 m(tier0 68))(W 0));[discriminate|].
 destruct(ld64 m(tier0 68)(W 0))as[base|error];[|discriminate].
 destruct(paramPutFuel fuel m base(add start(W 1))(W 0))as[[count after]|]eqn:Loop;[|discriminate].
 intro Run;injection Run as Values Final;subst values final;eapply param_put_fuel_array_frame;exact Loop.
Qed.
End AguaLFrontParamArrayFrame.
Print Assumptions AguaLFrontParamArrayFrame.param_put_model_array_frame.
