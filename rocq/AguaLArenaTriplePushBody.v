(** Complete actual triple push: exact packed-plus-wide append, original
    fingerprint growth and the returned index in either storage tier. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaAppend AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushPrefix AguaLArenaTriplePushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaAppend AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushPrefix AguaLArenaTriplePushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushBody.
Local Opaque U W fnvTriple.
Theorem triple_push_body_persistent kind p fuel s r final persistent scratch d dd:
 TripleFits kind(locals s 1)(locals s 2)(locals s 3)->
 locals s 0=W 0->TripleStore kind(heap s)false persistent scratch->
 tripleProbe kind(heap s)(W 0)(locals s 1)(locals s 2)(locals s 3)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(triplePushBody kind(mapS(lvF 6)(growCode(tripleSlotArray kind)Fingerprint)))s=Ok(r,final)->
 r=Returned[count(constructorSchema(tripleExprConstructor kind))(heap s)(W 0)] /\TripleStore kind(heap final)false
 (push tripleEq persistent(locals s 1,locals s 2,locals s 3)dd
 (decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 0)(count(constructorSchema(tripleExprConstructor kind))(heap s)(W 0)))))scratch.
Proof.
 intros Fit Tier Rel Probe Run;unfold triplePushBody in Run.
 destruct(triple_push_prefix kind p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Room Tail]]]]].
 rewrite Tier in Memory,T,Index,Room.
 pose proof(triple_append_persistent kind(heap s)persistent scratch(locals s 1)(locals s 2)(locals s 3)(locals s 4)d dd Fit Rel Probe Room)as Appended.
 rewrite <-Memory in Appended.
 destruct(triple_push_tail kind p fuel tripleGrowCondition mid r final false _ scratch
 ltac:(rewrite T;reflexivity)Appended Tail)as[Result Store].
 rewrite Index in Result;exact(conj Result Store).
Qed.
Theorem triple_push_body_scratch kind p fuel s r final on persistent scratch d dd:
 TripleFits kind(locals s 1)(locals s 2)(locals s 3)->
 locals s 0=W 1->TripleStore kind(heap s)on persistent scratch->
 tripleProbe kind(heap s)(W 1)(locals s 1)(locals s 2)(locals s 3)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(triplePushBody kind(mapS(lvF 6)(growCode(tripleSlotArray kind)Fingerprint)))s=Ok(r,final)->
 r=Returned[count(constructorSchema(tripleExprConstructor kind))(heap s)(W 1)] /\TripleStore kind(heap final)on persistent
 (push tripleEq scratch(locals s 1,locals s 2,locals s 3)dd
 (decode(makeHandle(constructorSchema(tripleExprConstructor kind))(W 1)(count(constructorSchema(tripleExprConstructor kind))(heap s)(W 1))))).
Proof.
 intros Fit Tier Rel Probe Run;unfold triplePushBody in Run.
 destruct(triple_push_prefix kind p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Room Tail]]]]].
 rewrite Tier in Memory,T,Index,Room.
 pose proof(triple_append_scratch kind(heap s)on persistent scratch(locals s 1)(locals s 2)(locals s 3)(locals s 4)d dd Fit Rel Probe Room)as Appended.
 rewrite <-Memory in Appended.
 destruct(triple_push_tail kind p fuel tripleGrowCondition mid r final on persistent _
 ltac:(rewrite T;reflexivity)Appended Tail)as[Result Store].
 rewrite Index in Result;exact(conj Result Store).
Qed.
End AguaLArenaTriplePushBody.
Print Assumptions AguaLArenaTriplePushBody.triple_push_body_persistent.
Print Assumptions AguaLArenaTriplePushBody.triple_push_body_scratch.
