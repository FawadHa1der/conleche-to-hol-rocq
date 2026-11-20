(** The actual metadata write and optional fingerprint-table growth leave
    every list slice and the allocation frontier unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaWriteRecord AguaLMapSource AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaRelation AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaStoreObservation
 AguaLArenaColumnStore AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListPushCode AguaLArenaUniverseListGrowthFrame.
Import ListNotations X64Words AguaL AguaLArenaWriteRecord AguaLMapSource AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaRelation AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaStoreObservation
 AguaLArenaColumnStore AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListPushCode AguaLArenaUniverseListGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListTailBounded.
Theorem universe_list_column_tail_other_arrays p fuel cond s r final:
 TierLayout(constructorSchema CLevels)(heap s)(locals s 0)->
 step p(exec p fuel)(Seq universeListPushColumn
  (Seq(Ite cond(mapS(lvF 13)(growCode 40 Fingerprint))Skip)(Return[Var 5])))s=Ok(r,final)->
 forall a,arr a<>58%nat->arr a<>40%nat->words(heap final)a=words(heap s)a.
Proof.
 intros Layout Run a Column Slots;unfold universeListPushColumn in Run;cbn[step evalE bind]in Run.
 destruct(bound(locals s 5)(words(heap s)(tierA 58(locals s 0))));cbn[bind]in Run;[|discriminate].
 rewrite(universe_list_growth_tail_arrays p fuel(constructorSchema CLevels)cond
  (setHeap s(set64(heap s)(tierA 58(locals s 0))(locals s 5)(locals s 7)))r final(constructor_schema_wf CLevels)
  (observed_layout (constructorSchema CLevels) (heap s) _ (locals s 0) (column_observation (constructorSchema CLevels) (heap s) 58 (locals s 0) (locals s 5) (locals s 7) ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))Layout)Run a Slots).
 apply words_set64_other;intro E;apply(f_equal arr)in E;exact(Column E).
Qed.
Theorem universe_list_column_tail_bounded p fuel cond s r final:
 TierLayout(constructorSchema CLevels)(heap s)(locals s 0)->UniverseListPoolBounded(heap s)->
 step p(exec p fuel)(Seq universeListPushColumn
  (Seq(Ite cond(mapS(lvF 13)(growCode 40 Fingerprint))Skip)(Return[Var 5])))s=Ok(r,final)->
 UniverseListPoolBounded(heap final).
Proof.
 intros Layout Bounds Run;pose proof(universe_list_column_tail_other_arrays p fuel cond s r final Layout Run)as Arrays.
 intros t i Tier Index;unfold count,readWord in Index;rewrite Arrays in Index by discriminate.
 unfold field,poolTop,readWord;rewrite !Arrays by discriminate;exact(Bounds t i Tier Index).
Qed.
End AguaLArenaUniverseListTailBounded.
Print Assumptions AguaLArenaUniverseListTailBounded.universe_list_column_tail_bounded.
