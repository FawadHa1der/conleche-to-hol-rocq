(** Full shared level stores survive a footprint belonging to a different
    constructor. This includes every metadata column and occupied hash slot. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation
  AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaNullaryAppend
  AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaProtectedObservations AguaLArenaProtectedLevelStores.
Unset Implicit Arguments.
Module AguaLArenaLevelStoresProtected.
Theorem level_stores_protected graph c m mf :
  c<>CZero -> c<>CSucc -> c<>CMax -> c<>CIMax -> c<>CParam ->
  ConstructorFrame c m mf -> LevelStores graph m -> LevelStores graph mf.
Proof.
  intros Z S M I P Frame [Zero [Succ [Max [IMax Param]]]].
  split; [eapply protected_level_nullary; eassumption|].
  split; [eapply protected_word_column; [exact S| | | |exact Frame|exact Succ]|].
  1-3: destruct c; discriminate.
  split; [eapply protected_packed_column; [exact M| | | |exact Frame|exact Max]|].
  1-3: destruct c; discriminate.
  split; [eapply protected_packed_column; [exact I| | | |exact Frame|exact IMax]|].
  1-3: destruct c; discriminate.
  eapply protected_word_store; eassumption.
Qed.
Print Assumptions level_stores_protected.
End AguaLArenaLevelStoresProtected.
