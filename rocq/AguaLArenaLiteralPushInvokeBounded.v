(** Both actual shared literal push invocations preserve allocated slice bounds. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded AguaLArenaLiteralPushCode AguaLArenaLiteralPushBounded.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded AguaLArenaLiteralPushCode AguaLArenaLiteralPushBounded.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushInvokeBounded.
Local Opaque U W.
Theorem literal_push_persistent_bounded kind p name fuel s o l h j d values final persistent scratch:
 LiteralRawStore(heap s)false persistent scratch->LiteralPoolBounded(heap s)->U o+U l<=U(poolTop(heap s))->
 h=literalRawHash(kind,poolWords(heap s)o l)->literalRawProbe kind(heap s)(W 0)o l=[W 0;W 0;j;d]->
 lookup p name=Some(completeLiteralPush kind)->invoke p(exec p fuel)name[W 0;o;l;h;j]s=Ok(values,final)->LiteralPoolBounded(heap final).
Proof.
 intros Rel Bounds Slice Hash Probe Lookup Run;apply invoke_body with(fd:=completeLiteralPush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))(State(heap s)(localsInit[W 0;o;l;h;j]))=Ok(r,last))in Body.
 pose proof(literal_push_body_persistent_bounded kind p fuel(State(heap s)(localsInit[W 0;o;l;h;j]))r last persistent scratch d eq_refl Rel Bounds Slice Hash Probe Body)as Bounded.
 subst final;exact Bounded.
Qed.
Print Assumptions literal_push_persistent_bounded.
Theorem literal_push_scratch_bounded kind p name fuel s o l h j d values final on persistent scratch:
 LiteralRawStore(heap s)on persistent scratch->LiteralPoolBounded(heap s)->U o+U l<=U(poolTop(heap s))->
 h=literalRawHash(kind,poolWords(heap s)o l)->literalRawProbe kind(heap s)(W 1)o l=[W 0;W 0;j;d]->
 lookup p name=Some(completeLiteralPush kind)->invoke p(exec p fuel)name[W 1;o;l;h;j]s=Ok(values,final)->LiteralPoolBounded(heap final).
Proof.
 intros Rel Bounds Slice Hash Probe Lookup Run;apply invoke_body with(fd:=completeLiteralPush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(literalPushBody kind(mapS(lvF 6)(growCode 3 Fingerprint)))(State(heap s)(localsInit[W 1;o;l;h;j]))=Ok(r,last))in Body.
 pose proof(literal_push_body_scratch_bounded kind p fuel(State(heap s)(localsInit[W 1;o;l;h;j]))r last on persistent scratch d eq_refl Rel Bounds Slice Hash Probe Body)as Bounded.
 subst final;exact Bounded.
Qed.
Print Assumptions literal_push_scratch_bounded.
End AguaLArenaLiteralPushInvokeBounded.
