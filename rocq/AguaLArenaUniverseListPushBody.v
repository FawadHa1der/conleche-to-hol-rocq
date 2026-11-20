(** The checked ls_push append and optional full growth retain the complete
    collision-safe store and both metadata columns, with the exact appended value. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaFindRenaming
 AguaLArenaGrowthSource AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaColumnAppendFrame
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListAppend
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushPrefix
 AguaLArenaUniverseListPushTail AguaLArenaUniverseListColumnTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaFindRenaming
 AguaLArenaGrowthSource AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaColumnAppendFrame
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListAppend
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushPrefix
 AguaLArenaUniverseListPushTail AguaLArenaUniverseListColumnTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushBody.
Local Opaque U W universeListHash.
Theorem universe_list_push_body_persistent p fuel s r final persistent scratch d:
 locals s 0=W 0->UniverseListColumns(heap s)false persistent scratch->
 locals s 3=universeListHash(poolWords(heap s)(locals s 1)(locals s 2))->
 universeListProbe(heap s)(W 0)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint)))s=Ok(r,final)->
 r=Returned[count(constructorSchema CLevels)(heap s)(W 0)] /\
 UniverseListColumns(heap final)false
 (push universeListEq persistent(poolWords(heap s)(locals s 1)(locals s 2))(locals s 7)
  (decode(makeHandle(constructorSchema CLevels)(W 0)(count(constructorSchema CLevels)(heap s)(W 0)))))scratch.
Proof.
 intros Tier[Rel[PC SC]]Hash Probe Run;unfold universeListPushBody in Run.
 destruct(universe_list_push_prefix p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Column[Room Tail]]]]]].
 rewrite Tier in Memory,T,Index,Room;rewrite Hash in Memory.
 pose proof(universe_list_append_persistent(heap s)persistent scratch(locals s 1)(locals s 2)(locals s 4)d(locals s 7)Rel Probe Room)as Appended.
 rewrite <-Memory in Appended.
 assert(Layout:TierLayout(constructorSchema CLevels)(heap mid)(locals mid 0)).
 { eapply store_tier_layout;[rewrite T;reflexivity|exact Appended]. }
 assert(Own:ColumnRelation(list word)(handle LevelsKind)word(W 0)58(fun x=>x)(heap mid)(locals mid 0)persistent).
 { rewrite Memory,T;apply append_column_relation;try discriminate;exact PC. }
 assert(Other:ColumnRelation(list word)(handle LevelsKind)word(W 0)58(fun x=>x)(heap mid)(W 1)scratch).
 { rewrite Memory;apply append_column_relation;try discriminate;exact SC. }
 assert(Count:U(locals mid 5)=Z.of_nat(List.length(nodes persistent))).
 { rewrite Index;destruct Rel as[_[_[PR Rest]]];exact(proj1 PR). }
 destruct(universe_list_column_tail_relation p fuel(list word)(handle LevelsKind)word(W 0)(constructorSchema CLevels)(fun x=>x)
  universeListGrowCondition mid r final persistent(W 1)scratch universeListEq(poolWords(heap s)(locals s 1)(locals s 2))(locals s 7)
  (decode(makeHandle(constructorSchema CLevels)(W 0)(count(constructorSchema CLevels)(heap s)(W 0))))
  (constructor_schema_wf CLevels)ltac:(discriminate)ltac:(discriminate)Layout Own Other Count Column ltac:(rewrite T;discriminate)Tail)
  as[OwnFinal OtherFinal].
 rewrite T in OwnFinal.
 destruct(universe_list_push_tail p fuel universeListGrowCondition mid r final false _ scratch ltac:(rewrite T;reflexivity)Appended Tail)as[Signal Store].
 rewrite Index in Signal;exact(conj Signal(conj Store(conj OwnFinal OtherFinal))).
Qed.
Theorem universe_list_push_body_scratch p fuel s r final on persistent scratch d:
 locals s 0=W 1->UniverseListColumns(heap s)on persistent scratch->
 locals s 3=universeListHash(poolWords(heap s)(locals s 1)(locals s 2))->
 universeListProbe(heap s)(W 1)(locals s 1)(locals s 2)=[W 0;W 0;locals s 4;d]->
 step p(exec p fuel)(universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint)))s=Ok(r,final)->
 r=Returned[count(constructorSchema CLevels)(heap s)(W 1)] /\
 UniverseListColumns(heap final)on persistent
 (push universeListEq scratch(poolWords(heap s)(locals s 1)(locals s 2))(locals s 7)
  (decode(makeHandle(constructorSchema CLevels)(W 1)(count(constructorSchema CLevels)(heap s)(W 1))))).
Proof.
 intros Tier[Rel[PC SC]]Hash Probe Run;unfold universeListPushBody in Run.
 destruct(universe_list_push_prefix p(exec p fuel)_ s r final Run)as[mid[Memory[T[Index[Column[Room Tail]]]]]].
 rewrite Tier in Memory,T,Index,Room;rewrite Hash in Memory.
 pose proof(universe_list_append_scratch(heap s)on persistent scratch(locals s 1)(locals s 2)(locals s 4)d(locals s 7)Rel Probe Room)as Appended.
 rewrite <-Memory in Appended.
 assert(Layout:TierLayout(constructorSchema CLevels)(heap mid)(locals mid 0)).
 { eapply store_tier_layout;[rewrite T;reflexivity|exact Appended]. }
 assert(Own:ColumnRelation(list word)(handle LevelsKind)word(W 0)58(fun x=>x)(heap mid)(locals mid 0)scratch).
 { rewrite Memory,T;apply append_column_relation;try discriminate;exact SC. }
 assert(Other:ColumnRelation(list word)(handle LevelsKind)word(W 0)58(fun x=>x)(heap mid)(W 0)persistent).
 { rewrite Memory;apply append_column_relation;try discriminate;exact PC. }
 assert(Count:U(locals mid 5)=Z.of_nat(List.length(nodes scratch))).
 { rewrite Index;destruct Rel as[_[_[PR[SR Rest]]]];exact(proj1 SR). }
 destruct(universe_list_column_tail_relation p fuel(list word)(handle LevelsKind)word(W 0)(constructorSchema CLevels)(fun x=>x)
  universeListGrowCondition mid r final scratch(W 0)persistent universeListEq(poolWords(heap s)(locals s 1)(locals s 2))(locals s 7)
  (decode(makeHandle(constructorSchema CLevels)(W 1)(count(constructorSchema CLevels)(heap s)(W 1))))
  (constructor_schema_wf CLevels)ltac:(discriminate)ltac:(discriminate)Layout Own Other Count Column ltac:(rewrite T;discriminate)Tail)
  as[OwnFinal OtherFinal].
 rewrite T in OwnFinal.
 destruct(universe_list_push_tail p fuel universeListGrowCondition mid r final on persistent _ ltac:(rewrite T;reflexivity)Appended Tail)as[Signal Store].
 rewrite Index in Signal;exact(conj Signal(conj Store(conj OtherFinal OwnFinal))).
Qed.
End AguaLArenaUniverseListPushBody.
Print Assumptions AguaLArenaUniverseListPushBody.universe_list_push_body_persistent.
Print Assumptions AguaLArenaUniverseListPushBody.universe_list_push_body_scratch.
