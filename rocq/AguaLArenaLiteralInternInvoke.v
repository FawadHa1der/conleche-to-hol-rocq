(** Actual intern_lit and intern_lit_str returns exactly the independent logical two-tier intern
    result and complete metadata store; no child invocation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaStringReadCode AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternComplete AguaLArenaLiteralInternModel.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaStringReadCode AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternComplete AguaLArenaLiteralInternModel.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternInvoke.
Local Opaque U W universeListHash literalInternModel.
Theorem literal_intern_invoke kind p fuel name hashName findName matchName eqName pushName pb sb s o l on persistent scratch values final:
 WordBases(constructorSchema CLit)pb sb->LiteralRawStore(heap s)on persistent scratch->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->
 lookup p matchName=Some(exactLiteralMatch kind eqName)->lookup p findName=Some(exactLiteralFind matchName)->
 lookup p pushName=Some(completeLiteralPush kind)->lookup p name=Some(exactUniverseListIntern hashName findName pushName pb sb)->
 invoke p(exec p fuel)name[o;l]s=Ok(values,final)->locals final=locals s /\
 exists value,values=[value] /\
 let '(h,persistent',scratch'):=literalInternModel(kind,poolWords(heap s)o l)(W 0)on persistent scratch in
 decode value=h /\LiteralRawStore(heap final)on persistent' scratch'.
Proof.
 intros Bases Store Hash Eq Match Find Push Lookup Run.
 apply invoke_body with(fd:=exactUniverseListIntern hashName findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)(State(heap s)(localsInit[o;l]))=Ok(r,last))in Body.
 destruct(literal_intern_body kind p fuel hashName findName matchName eqName pushName pb sb(State(heap s)(localsInit[o;l]))
 on persistent scratch r last Store Hash Eq Match Find Push Body)as[value[Signal Outcome]].
 subst r;cbn[retVal]in Values;subst final;split;[reflexivity|exists value;split;[exact Values|]].
 exact(literal_intern_model pb sb(kind,poolWords(heap s)o l)(W 0)(heap s)on persistent scratch value(heap last)
 Bases Store Outcome).
Qed.
End AguaLArenaLiteralInternInvoke.
Print Assumptions AguaLArenaLiteralInternInvoke.literal_intern_invoke.
