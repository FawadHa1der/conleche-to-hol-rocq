(** Complete actual shared literal push, including every original growth
    branch, preserves full discriminator-aware persistent and scratch stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaAppend AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawAppend AguaLArenaLiteralPushCode AguaLArenaLiteralPushPrefix AguaLArenaLiteralPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaAppend AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawAppend AguaLArenaLiteralPushCode AguaLArenaLiteralPushPrefix AguaLArenaLiteralPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushBody.
Local Opaque U W literalRawHash.
Theorem literal_push_body_persistent kind p fuel s r final persistent scratch d dd:
 locals s 0=W 0->LiteralRawStore(heap s)false persistent scratch->
 locals s 3=literalRawHash(kind,poolWords(heap s)(locals s 1)(locals s 2))->
 literalRawProbe kind(heap s)(W 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))s=Ok(r,final)->
 r=Returned[count(constructorSchema CLit)(heap s)(W 0)] /\LiteralRawStore(heap final)false
 (push literalRawEq persistent(kind,poolWords(heap s)(locals s 1)(locals s 2))dd
 (decode(makeHandle(constructorSchema CLit)(W 0)(count(constructorSchema CLit)(heap s)(W 0)))))scratch.
Proof.
 intros Tier Rel Hash Probe Run;unfold literalPushBody in Run.
 destruct(literal_push_prefix kind p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Room Tail]]]]].
 rewrite Tier in Memory,T,Index,Room;rewrite Hash in Memory.
 pose proof(literal_raw_append_persistent kind(heap s)persistent scratch(locals s 1)(locals s 2)(locals s 4)d dd Rel Probe Room)as Appended.
 rewrite <-Memory in Appended.
 destruct(literal_push_tail p fuel literalGrowCondition mid r final false _ scratch ltac:(rewrite T;reflexivity)Appended Tail)as[Result Store].
 rewrite Index in Result;exact(conj Result Store).
Qed.
Theorem literal_push_body_scratch kind p fuel s r final on persistent scratch d dd:
 locals s 0=W 1->LiteralRawStore(heap s)on persistent scratch->
 locals s 3=literalRawHash(kind,poolWords(heap s)(locals s 1)(locals s 2))->
 literalRawProbe kind(heap s)(W 1)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))s=Ok(r,final)->
 r=Returned[count(constructorSchema CLit)(heap s)(W 1)] /\LiteralRawStore(heap final)on persistent
 (push literalRawEq scratch(kind,poolWords(heap s)(locals s 1)(locals s 2))dd
 (decode(makeHandle(constructorSchema CLit)(W 1)(count(constructorSchema CLit)(heap s)(W 1))))).
Proof.
 intros Tier Rel Hash Probe Run;unfold literalPushBody in Run.
 destruct(literal_push_prefix kind p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Room Tail]]]]].
 rewrite Tier in Memory,T,Index,Room;rewrite Hash in Memory.
 pose proof(literal_raw_append_scratch kind(heap s)on persistent scratch(locals s 1)(locals s 2)(locals s 4)d dd Rel Probe Room)as Appended.
 rewrite <-Memory in Appended.
 destruct(literal_push_tail p fuel literalGrowCondition mid r final on persistent _ ltac:(rewrite T;reflexivity)Appended Tail)as[Result Store].
 rewrite Index in Result;exact(conj Result Store).
Qed.
End AguaLArenaLiteralPushBody.
Print Assumptions AguaLArenaLiteralPushBody.literal_push_body_persistent.
Print Assumptions AguaLArenaLiteralPushBody.literal_push_body_scratch.
