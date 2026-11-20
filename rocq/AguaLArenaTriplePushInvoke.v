(** Actual complete let/projection push invocations restore caller locals
    and preserve the full store after exact insertion and optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushInvoke.
Local Opaque U W.
Theorem triple_push_persistent kind p name fuel s a b c j d dd values final persistent scratch:
 TripleFits kind a b c->TripleStore kind(heap s)false persistent scratch->
 tripleProbe kind(heap s)(W 0)a b c=[W 0;W 0;j;d]->
 lookup p name=Some(completeTriplePush kind)->invoke p(exec p fuel)name[W 0;a;b;c;j]s=Ok(values,final)->
 values=[count(constructorSchema(tripleExprConstructor kind))(heap s)(W 0)] /\locals final=locals s /\
 TripleStore kind(heap final)false (push tripleEq persistent(a,b,c)dd(decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 0)(count(constructorSchema(tripleExprConstructor kind))(heap s)(W 0)))))scratch.
Proof.
 intros Fit Rel Probe Lookup Run;apply invoke_body with(fd:=completeTriplePush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(triplePushBody kind(mapS(lvF 6)(growCode(tripleSlotArray kind)Fingerprint)))
 (State(heap s)(localsInit[W 0;a;b;c;j]))=Ok(r,last))in Body.
 destruct(triple_push_body_persistent kind p fuel(State(heap s)(localsInit[W 0;a;b;c;j]))r last
 persistent scratch d dd Fit eq_refl Rel Probe Body)as[Signal Store].
 subst r;cbn[retVal]in Values;split;[exact Values|];subst final;split;[reflexivity|exact Store].
Qed.
Theorem triple_push_scratch kind p name fuel s a b c j d dd values final on persistent scratch:
 TripleFits kind a b c->TripleStore kind(heap s)on persistent scratch->
 tripleProbe kind(heap s)(W 1)a b c=[W 0;W 0;j;d]->
 lookup p name=Some(completeTriplePush kind)->invoke p(exec p fuel)name[W 1;a;b;c;j]s=Ok(values,final)->
 values=[count(constructorSchema(tripleExprConstructor kind))(heap s)(W 1)] /\locals final=locals s /\
 TripleStore kind(heap final)on persistent(push tripleEq scratch(a,b,c)dd(decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 1)(count(constructorSchema(tripleExprConstructor kind))(heap s)(W 1))))).
Proof.
 intros Fit Rel Probe Lookup Run;apply invoke_body with(fd:=completeTriplePush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(triplePushBody kind(mapS(lvF 6)(growCode(tripleSlotArray kind)Fingerprint)))
 (State(heap s)(localsInit[W 1;a;b;c;j]))=Ok(r,last))in Body.
 destruct(triple_push_body_scratch kind p fuel(State(heap s)(localsInit[W 1;a;b;c;j]))r last
 on persistent scratch d dd Fit eq_refl Rel Probe Body)as[Signal Store].
 subst r;cbn[retVal]in Values;split;[exact Values|];subst final;split;[reflexivity|exact Store].
Qed.
End AguaLArenaTriplePushInvoke.
Print Assumptions AguaLArenaTriplePushInvoke.triple_push_persistent.
Print Assumptions AguaLArenaTriplePushInvoke.triple_push_scratch.
