(** Complete actual ls_push invocation derives its metadata by executing the
    real pool scan, then appends the full word sequence through checked growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaPoolReadback
 AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadModel AguaLArenaUniverseListReadLoop
 AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaPoolReadback
 AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadModel AguaLArenaUniverseListReadLoop
 AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushBody.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushInvoke.
Local Opaque U W universeListHash universeListParam.
Theorem universe_list_push_persistent p name table fuel s o l hash j d values final persistent scratch:
 UniverseListColumns(heap s)false persistent scratch->hash=universeListHash(poolWords(heap s)o l)->
 universeListProbe(heap s)(W 0)o l=[W 0;W 0;j;d]->lookup p name=Some(completeUniverseListPush table)->
 invoke p(exec p fuel)name[W 0;o;l;hash;j]s=Ok(values,final)->
 values=[count(constructorSchema CLevels)(heap s)(W 0)] /\locals final=locals s /\
 UniverseListColumns(heap final)false (push universeListEq persistent(poolWords(heap s)o l)(universeListParam table(heap s)o l)(decode(makeHandle(constructorSchema CLevels)(W 0)(count(constructorSchema CLevels)(heap s)(W 0))))) scratch.
Proof.
 intros Rel Hash Probe Lookup Run;apply invoke_body with(fd:=completeUniverseListPush table)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(Seq(universeListReadPrefix table)(universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint))))
 (State(heap s)(localsInit[W 0;o;l;hash;j]))=Ok(r,last))in Body.
 destruct(universe_list_read_then p table fuel _ (State(heap s)(localsInit[W 0;o;l;hash;j]))r last Body)
 as[mid[Memory[Value[Frame Tail]]]].
 destruct(universe_list_push_body_persistent p fuel mid r last persistent scratch d
 ltac:(rewrite Frame by lia;reflexivity)ltac:(rewrite Memory;exact Rel)
 ltac:(rewrite Frame by lia;rewrite Memory,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia));exact Hash)
 ltac:(rewrite Memory,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)),(Frame 4%nat ltac:(lia));exact Probe)Tail)
 as[Signal Store].
 rewrite Memory in Signal,Store;rewrite Value,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia))in Store.
 subst r;cbn[retVal heap]in Values;split;[exact Values|];subst final;split;[reflexivity|exact Store].
Qed.
Print Assumptions universe_list_push_persistent.
Theorem universe_list_push_scratch p name table fuel s o l hash j d values final on persistent scratch:
 UniverseListColumns(heap s)on persistent scratch->hash=universeListHash(poolWords(heap s)o l)->
 universeListProbe(heap s)(W 1)o l=[W 0;W 0;j;d]->lookup p name=Some(completeUniverseListPush table)->
 invoke p(exec p fuel)name[W 1;o;l;hash;j]s=Ok(values,final)->
 values=[count(constructorSchema CLevels)(heap s)(W 1)] /\locals final=locals s /\
 UniverseListColumns(heap final)on persistent (push universeListEq scratch(poolWords(heap s)o l)(universeListParam table(heap s)o l)(decode(makeHandle(constructorSchema CLevels)(W 1)(count(constructorSchema CLevels)(heap s)(W 1))))).
Proof.
 intros Rel Hash Probe Lookup Run;apply invoke_body with(fd:=completeUniverseListPush table)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(Seq(universeListReadPrefix table)(universeListPushBody(mapS(lvF 13)(growCode 40 Fingerprint))))
 (State(heap s)(localsInit[W 1;o;l;hash;j]))=Ok(r,last))in Body.
 destruct(universe_list_read_then p table fuel _ (State(heap s)(localsInit[W 1;o;l;hash;j]))r last Body)
 as[mid[Memory[Value[Frame Tail]]]].
 destruct(universe_list_push_body_scratch p fuel mid r last on persistent scratch d
 ltac:(rewrite Frame by lia;reflexivity)ltac:(rewrite Memory;exact Rel)
 ltac:(rewrite Frame by lia;rewrite Memory,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia));exact Hash)
 ltac:(rewrite Memory,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)),(Frame 4%nat ltac:(lia));exact Probe)Tail)
 as[Signal Store].
 rewrite Memory in Signal,Store;rewrite Value,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia))in Store.
 subst r;cbn[retVal heap]in Values;split;[exact Values|];subst final;split;[reflexivity|exact Store].
Qed.
Print Assumptions universe_list_push_scratch.
End AguaLArenaUniverseListPushInvoke.
