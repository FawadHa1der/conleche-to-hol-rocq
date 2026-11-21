(** Whole original shared literal push calls preserve complete physical
    stores and caller locals, including original fingerprint growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPushCode AguaLArenaLiteralPushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPushCode AguaLArenaLiteralPushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushInvoke.
Local Opaque U W.
Theorem literal_push_persistent kind p name fuel s o l h j d dd values final persistent scratch:
 LiteralRawStore(heap s)false persistent scratch->h=literalRawHash(kind,poolWords(heap s)o l)->
 literalRawProbe kind(heap s)(W 0)o l=[W 0;W 0;j;d]->lookup p name=Some(completeLiteralPush kind)->
 invoke p(exec p fuel)name[W 0;o;l;h;j]s=Ok(values,final)->
 values=[count(constructorSchema CLit)(heap s)(W 0)] /\locals final=locals s /\LiteralRawStore(heap final)false
 (push literalRawEq persistent(kind,poolWords(heap s)o l)dd(decode(makeHandle(constructorSchema CLit)(W 0)(count(constructorSchema CLit)(heap s)(W 0)))))scratch.
Proof.
 intros Rel Hash Probe Lookup Run;apply invoke_body with(fd:=completeLiteralPush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))(State(heap s)(localsInit[W 0;o;l;h;j]))=Ok(r,last))in Body.
 destruct(literal_push_body_persistent kind p fuel(State(heap s)(localsInit[W 0;o;l;h;j]))r last persistent scratch d dd eq_refl Rel Hash Probe Body)as[Signal Store].
 subst r;cbn[retVal]in Values;split;[exact Values|];subst final;split;[reflexivity|exact Store].
Qed.
Theorem literal_push_scratch kind p name fuel s o l h j d dd values final on persistent scratch:
 LiteralRawStore(heap s)on persistent scratch->h=literalRawHash(kind,poolWords(heap s)o l)->
 literalRawProbe kind(heap s)(W 1)o l=[W 0;W 0;j;d]->lookup p name=Some(completeLiteralPush kind)->
 invoke p(exec p fuel)name[W 1;o;l;h;j]s=Ok(values,final)->
 values=[count(constructorSchema CLit)(heap s)(W 1)] /\locals final=locals s /\LiteralRawStore(heap final)on persistent
 (push literalRawEq scratch(kind,poolWords(heap s)o l)dd(decode(makeHandle(constructorSchema CLit)(W 1)(count(constructorSchema CLit)(heap s)(W 1))))).
Proof.
 intros Rel Hash Probe Lookup Run;apply invoke_body with(fd:=completeLiteralPush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))(State(heap s)(localsInit[W 1;o;l;h;j]))=Ok(r,last))in Body.
 destruct(literal_push_body_scratch kind p fuel(State(heap s)(localsInit[W 1;o;l;h;j]))r last on persistent scratch d dd eq_refl Rel Hash Probe Body)as[Signal Store].
 subst r;cbn[retVal]in Values;split;[exact Values|];subst final;split;[reflexivity|exact Store].
Qed.
End AguaLArenaLiteralPushInvoke.
Print Assumptions AguaLArenaLiteralPushInvoke.literal_push_persistent.
Print Assumptions AguaLArenaLiteralPushInvoke.literal_push_scratch.
