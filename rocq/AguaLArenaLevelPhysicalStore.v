(** The level metadata interface is obtained from the five existing full
    tier-store relations and their three ColumnRelations. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaRelation AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaLevelPhysical.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaRelation AguaLArenaColumns AguaLArenaLevelGraph AguaLArenaLevelPhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelPhysicalStore.
Local Opaque U W.
Theorem level_tier_observed_of_stores rows m t
  zs ss ms ims ps ze se me ime pe zr sr mr imr pr zh sh mh imh ph zk sk mk imk pk :
  countAddress zs=W 8 -> countAddress ss=W 6 -> countAddress ms=W 10 ->
  countAddress ims=W 12 -> countAddress ps=W 14 ->
  TierRelation unit word LevelKind zs ze zr zh zk m t (zeroRows rows) ->
  TierRelation word word LevelKind ss se sr sh sk m t (succRows rows) ->
  TierRelation (word*word) word LevelKind ms me mr mh mk m t (maxRows rows) ->
  TierRelation (word*word) word LevelKind ims ime imr imh imk m t (imaxRows rows) ->
  TierRelation word word LevelKind ps pe pr ph pk m t (paramRows rows) ->
  ColumnRelation word (handle LevelKind) word (W 0) 55 (fun d=>d) m t (succRows rows) ->
  ColumnRelation (word*word) (handle LevelKind) word (W 0) 56 (fun d=>d) m t (maxRows rows) ->
  ColumnRelation (word*word) (handle LevelKind) word (W 0) 57 (fun d=>d) m t (imaxRows rows) ->
  LevelTierObserved rows m t.
Proof.
  intros ZC SC MC IC PC [ZCount _] [SCount _] [MCount _] [ICount _] [PCount _] SCol MCol ICol.
  unfold count in ZCount,SCount,MCount,ICount,PCount.
  rewrite ZC in ZCount; rewrite SC in SCount; rewrite MC in MCount;
    rewrite IC in ICount; rewrite PC in PCount.
  constructor; assumption.
Qed.
Print Assumptions level_tier_observed_of_stores.
End AguaLArenaLevelPhysicalStore.
