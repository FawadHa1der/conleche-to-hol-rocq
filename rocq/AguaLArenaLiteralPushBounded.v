(** Both actual literal pushes retain their new and old pool slice bounds
    through checked record insertion and complete fingerprint-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaLiteralPoolBounded AguaLArenaLiteralAppendBounded
 AguaLArenaLiteralTailBounded AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowthSource
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPushCode AguaLArenaLiteralPushPrefix AguaLArenaLiteralRawAppend.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaLiteralPoolBounded AguaLArenaLiteralAppendBounded
 AguaLArenaLiteralTailBounded AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowthSource
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPushCode AguaLArenaLiteralPushPrefix AguaLArenaLiteralRawAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushBounded.
Local Opaque U W literalRawHash.
Theorem literal_push_body_persistent_bounded kind p fuel s r final persistent scratch d:
 locals s 0=W 0->LiteralRawStore(heap s)false persistent scratch->LiteralPoolBounded(heap s)->
 U(locals s 1)+U(locals s 2)<=U(poolTop(heap s))->
 locals s 3=literalRawHash(kind,poolWords(heap s)(locals s 1)(locals s 2))->
 literalRawProbe kind(heap s)(W 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))s=Ok(r,final)->
 LiteralPoolBounded(heap final).
Proof.
 intros Tier Store Bounds Slice Hash Probe Run;unfold literalPushBody in Run.
 destruct(literal_push_prefix kind p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Room Tail]]]]].
 pose proof(literal_append_bounded kind(heap s)false persistent scratch(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)
 Store Bounds ltac:(rewrite Tier;reflexivity)Room Slice)as AfterBounds;rewrite <-Memory in AfterBounds.
 rewrite Tier in Memory,T,Room;rewrite Hash in Memory.
 pose proof(literal_raw_append_persistent kind(heap s)persistent scratch(locals s 1)(locals s 2)(locals s 4)d(W 0)Store Probe Room)as Appended.
 rewrite <-Memory in Appended.
 apply(literal_tail_bounded p fuel literalGrowCondition mid r final);[|exact AfterBounds|exact Tail].
 eapply store_tier_layout;[rewrite T;reflexivity|exact Appended].
Qed.
Theorem literal_push_body_scratch_bounded kind p fuel s r final on persistent scratch d:
 locals s 0=W 1->LiteralRawStore(heap s)on persistent scratch->LiteralPoolBounded(heap s)->
 U(locals s 1)+U(locals s 2)<=U(poolTop(heap s))->
 locals s 3=literalRawHash(kind,poolWords(heap s)(locals s 1)(locals s 2))->
 literalRawProbe kind(heap s)(W 1)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))s=Ok(r,final)->
 LiteralPoolBounded(heap final).
Proof.
 intros Tier Store Bounds Slice Hash Probe Run;unfold literalPushBody in Run.
 destruct(literal_push_prefix kind p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Room Tail]]]]].
 pose proof(literal_append_bounded kind(heap s)on persistent scratch(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)
 Store Bounds ltac:(rewrite Tier;reflexivity)Room Slice)as AfterBounds;rewrite <-Memory in AfterBounds.
 rewrite Tier in Memory,T,Room;rewrite Hash in Memory.
 pose proof(literal_raw_append_scratch kind(heap s)on persistent scratch(locals s 1)(locals s 2)(locals s 4)d(W 0)Store Probe Room)as Appended.
 rewrite <-Memory in Appended.
 apply(literal_tail_bounded p fuel literalGrowCondition mid r final);[|exact AfterBounds|exact Tail].
 eapply store_tier_layout;[rewrite T;reflexivity|exact Appended].
Qed.
End AguaLArenaLiteralPushBounded.
Print Assumptions AguaLArenaLiteralPushBounded.literal_push_body_persistent_bounded.
Print Assumptions AguaLArenaLiteralPushBounded.literal_push_body_scratch_bounded.
