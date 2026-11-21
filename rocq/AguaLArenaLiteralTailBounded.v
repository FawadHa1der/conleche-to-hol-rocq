(** Actual optional fingerprint growth preserves every literal record slice
    and the allocation frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralGrowthFrame.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralTailBounded.
Theorem literal_tail_bounded p fuel cond s r final:
 TierLayout(constructorSchema CLit)(heap s)(locals s 0)->LiteralPoolBounded(heap s)->
 step p(exec p fuel)(Seq(Ite cond(mapS(lvF 6)(growCode 3 Fingerprint))Skip)(Return[Var 5]))s=Ok(r,final)->
 LiteralPoolBounded(heap final).
Proof.
 intros Layout Bounds Run;pose proof(literal_growth_tail_arrays p fuel(constructorSchema CLit)cond s r final(constructor_schema_wf CLit)Layout Run)as Arrays.
 intros t i Tier Index;unfold count,readWord in Index;rewrite Arrays in Index by discriminate.
 unfold field,poolTop,readWord;rewrite !Arrays by discriminate;exact(Bounds t i Tier Index).
Qed.
End AguaLArenaLiteralTailBounded.
Print Assumptions AguaLArenaLiteralTailBounded.literal_tail_bounded.
