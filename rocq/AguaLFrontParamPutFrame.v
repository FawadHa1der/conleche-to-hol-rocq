(** Every successful parameter-vector load writes only declaration storage.
    All input bytes, globals, arena stores and source-ID tables survive. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaWriteRecord AguaLFrontIdLookup
 AguaLFrontDeclMemoryFrame AguaLFrontParamPutModel.
Import X64Words AguaL AguaLBceState AguaLArenaWriteRecord AguaLFrontIdLookup
 AguaLFrontDeclMemoryFrame AguaLFrontParamPutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutFrame.
Record ParamWriteFrame m final:Prop:={
 param_decl_frame:DeclWriteFrame m final;
 param_bytes:forall a,bytes final a=bytes m a;
 param_globals:forall a,globals final a=globals m a
}.
Theorem param_frame_refl m:ParamWriteFrame m m.
Proof. constructor;try(constructor;intros;reflexivity);intros;reflexivity. Qed.
Theorem param_frame_trans a b c:ParamWriteFrame a b->ParamWriteFrame b c->ParamWriteFrame a c.
Proof.
 intros[[Arrays Sizes]Bytes Globals][[Arrays' Sizes']Bytes' Globals'];constructor.
 - constructor;intros;[rewrite Arrays',Arrays by assumption|rewrite Sizes',Sizes];reflexivity.
 - intro n;now rewrite Bytes',Bytes.
 - intro n;now rewrite Globals',Globals.
Qed.
Theorem param_frame_write m i value:ParamWriteFrame m(set64 m(tier0 68)i value).
Proof.
 constructor;try(intros;reflexivity);constructor.
 - intros a Other;apply words_set64_other;intro Same;subst a;apply Other;right;left;reflexivity.
 - intro a;apply size_set64.
Qed.
Local Opaque U W add frontIdLookup.
Theorem param_put_next_frame m base cursor count next:
 paramPutNext m base cursor count=Some next->
 match next with ParamPutDone _ final|ParamPutMore _ _ final=>ParamWriteFrame m final end.
Proof.
 unfold paramPutNext,paramPutNumberModel,paramPutAppendModel,paramPutFinishModel.
 repeat match goal with
 | |-context[if ?b then _ else _]=>destruct b
 | |-context[match frontIdLookup ?a ?c ?schema ?m ?i with _=>_ end]=>destruct(frontIdLookup a c schema m i)
 end;try discriminate;
 intro Run;injection Run as Same;subst next;apply param_frame_write||apply param_frame_refl.
Qed.
Theorem param_put_fuel_frame fuel m base cursor count returned final:
 paramPutFuel fuel m base cursor count=Some(returned,final)->ParamWriteFrame m final.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Run;[discriminate|].
 cbn[paramPutFuel]in Run;destruct(paramPutNext m base cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(param_put_next_frame m base cursor count next Next)as Frame.
 destruct next as[result after|next result after].
 - injection Run as Count Final;subst returned final;exact Frame.
 - eapply param_frame_trans;[exact Frame|eapply IH;exact Run].
Qed.
Theorem param_put_model_frame fuel m start values final:
 paramPutModel fuel m start=Some(values,final)->ParamWriteFrame m final.
Proof.
 unfold paramPutModel;destruct(eqb(len64 m(tier0 68))(W 0));[discriminate|].
 destruct(ld64 m(tier0 68)(W 0))as[base|error];[|discriminate].
 destruct(paramPutFuel fuel m base(add start(W 1))(W 0))as[[count after]|]eqn:Loop;[|discriminate].
 intro Run;injection Run as Values Final;subst values final;eapply param_put_fuel_frame;exact Loop.
Qed.
End AguaLFrontParamPutFrame.
Print Assumptions AguaLFrontParamPutFrame.param_put_model_frame.
