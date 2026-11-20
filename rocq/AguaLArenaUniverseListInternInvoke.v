(** Actual intern_ls returns exactly the independent logical two-tier intern
    result and complete metadata store; no child invocation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaStringReadCode AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternComplete AguaLArenaUniverseListInternModel.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaStringReadCode AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternComplete AguaLArenaUniverseListInternModel.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternInvoke.
Local Opaque U W universeListHash universeListParam universeListInternModel.
Theorem universe_list_intern_invoke p fuel table name hashName findName matchName eqName pushName pb sb s o l on persistent scratch values final:
 WordBases(constructorSchema CLevels)pb sb->UniverseListColumns(heap s)on persistent scratch->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->
 lookup p matchName=Some(exactUniverseListMatch eqName)->lookup p findName=Some(exactUniverseListFind matchName)->
 lookup p pushName=Some(completeUniverseListPush table)->lookup p name=Some(exactUniverseListIntern hashName findName pushName pb sb)->
 invoke p(exec p fuel)name[o;l]s=Ok(values,final)->locals final=locals s /\
 exists value,values=[value] /\
 let '(h,persistent',scratch'):=universeListInternModel(poolWords(heap s)o l)(universeListParam table(heap s)o l)on persistent scratch in
 decode value=h /\UniverseListColumns(heap final)on persistent' scratch'.
Proof.
 intros Bases Store Hash Eq Match Find Push Lookup Run.
 apply invoke_body with(fd:=exactUniverseListIntern hashName findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)(State(heap s)(localsInit[o;l]))=Ok(r,last))in Body.
 destruct(universe_list_intern_body p fuel table hashName findName matchName eqName pushName pb sb(State(heap s)(localsInit[o;l]))
 on persistent scratch r last Store Hash Eq Match Find Push Body)as[value[Signal Outcome]].
 subst r;cbn[retVal]in Values;subst final;split;[reflexivity|exists value;split;[exact Values|]].
 exact(universe_list_intern_model pb sb(poolWords(heap s)o l)(universeListParam table(heap s)o l)(heap s)on persistent scratch value(heap last)
 Bases Store Outcome).
Qed.
End AguaLArenaUniverseListInternInvoke.
Print Assumptions AguaLArenaUniverseListInternInvoke.universe_list_intern_invoke.
