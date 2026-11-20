(** Exact ls_push first appends the bounded slice and then executes its
    real metadata column write and optional fingerprint-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListAppendBounded
 AguaLArenaUniverseListTailBounded AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowthSource
 AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushPrefix AguaLArenaUniverseListAppend.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListAppendBounded
 AguaLArenaUniverseListTailBounded AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaGrowthSource
 AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushPrefix AguaLArenaUniverseListAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushBounded.
Local Opaque U W universeListHash.
Theorem universe_list_push_body_persistent_bounded p fuel s r final persistent scratch d:
 locals s 0=W 0->UniverseListStore(heap s)false persistent scratch->UniverseListPoolBounded(heap s)->
 U(locals s 1)+U(locals s 2)<=U(poolTop(heap s))->
 locals s 3=universeListHash(poolWords(heap s)(locals s 1)(locals s 2))->
 universeListProbe(heap s)(W 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint)))s=Ok(r,final)->
 UniverseListPoolBounded(heap final).
Proof.
 intros Tier Store Bounds Slice Hash Probe Run;unfold universeListPushBody in Run.
 destruct(universe_list_push_prefix p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Column[Room Tail]]]]]].
 pose proof(universe_list_append_bounded(heap s)false persistent scratch(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)
 Store Bounds ltac:(rewrite Tier;reflexivity)Room Slice)as AfterBounds;rewrite <-Memory in AfterBounds.
 rewrite Tier in Memory,T,Room;rewrite Hash in Memory.
 pose proof(universe_list_append_persistent(heap s)persistent scratch(locals s 1)(locals s 2)(locals s 4)d(locals s 7)Store Probe Room)as Appended.
 rewrite <-Memory in Appended.
 apply(universe_list_column_tail_bounded p fuel universeListGrowCondition mid r final);[|exact AfterBounds|exact Tail].
 eapply store_tier_layout;[rewrite T;reflexivity|exact Appended].
Qed.
Theorem universe_list_push_body_scratch_bounded p fuel s r final on persistent scratch d:
 locals s 0=W 1->UniverseListStore(heap s)on persistent scratch->UniverseListPoolBounded(heap s)->
 U(locals s 1)+U(locals s 2)<=U(poolTop(heap s))->
 locals s 3=universeListHash(poolWords(heap s)(locals s 1)(locals s 2))->
 universeListProbe(heap s)(W 1)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint)))s=Ok(r,final)->
 UniverseListPoolBounded(heap final).
Proof.
 intros Tier Store Bounds Slice Hash Probe Run;unfold universeListPushBody in Run.
 destruct(universe_list_push_prefix p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Column[Room Tail]]]]]].
 pose proof(universe_list_append_bounded(heap s)on persistent scratch(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)
 Store Bounds ltac:(rewrite Tier;reflexivity)Room Slice)as AfterBounds;rewrite <-Memory in AfterBounds.
 rewrite Tier in Memory,T,Room;rewrite Hash in Memory.
 pose proof(universe_list_append_scratch(heap s)on persistent scratch(locals s 1)(locals s 2)(locals s 4)d(locals s 7)Store Probe Room)as Appended.
 rewrite <-Memory in Appended.
 apply(universe_list_column_tail_bounded p fuel universeListGrowCondition mid r final);[|exact AfterBounds|exact Tail].
 eapply store_tier_layout;[rewrite T;reflexivity|exact Appended].
Qed.
End AguaLArenaUniverseListPushBounded.
Print Assumptions AguaLArenaUniverseListPushBounded.universe_list_push_body_persistent_bounded.
Print Assumptions AguaLArenaUniverseListPushBounded.universe_list_push_body_scratch_bounded.
