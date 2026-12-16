(** Sort, constant and universe-list pushes, with the actual metadata
    reads, renamed constant body, list scan and complete grow branches. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLPendingPinWrites
  AguaLArenaLevelColumnRead AguaLArenaColumnWordPushPrefix AguaLArenaUniverseListReadLoop
  AguaLArenaUniverseListPushPrefix AguaLArenaConstColumnRead AguaLArenaColumnPackedPushPrefix
  AguaLArenaPackedColumnRenaming AguaLArenaColumnPackedPushCode
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLMapExec AguaLMapSource
  AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLPendingPinWrites
  AguaLArenaLevelColumnRead AguaLArenaColumnWordPushPrefix AguaLArenaUniverseListReadLoop
  AguaLArenaUniverseListPushPrefix AguaLArenaConstColumnRead AguaLArenaColumnPackedPushPrefix
  AguaLArenaPackedColumnRenaming AguaLArenaColumnPackedPushCode
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLMapExec AguaLMapSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinColumns.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec.

Lemma sort_push : Writes CSort.
Proof.
  intros k tail m r t Run.
  destruct (level_column_then P (exec P k) AguaCheckerSourceData0000
    (skipHeads 1 (body (code CSort))) (State m (localsInit (W 0 :: tail))) r t Run)
    as (pre & Heap & _ & Locals & Next).
  destruct (column_word_push_prefix P (exec P k) (constructorSchema CSort)
    59 (post CSort) pre r t (constructor_schema_wf CSort) eq_refl Next)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)) in Mem.
  exact (AguaLPendingPinRecord.append CSort k (post CSort) mid r t m
    (written CSort tail) _ _ Mem Room (length CSort tail (or_introl eq_refl))
    (safe CSort (or_introl eq_refl)) Tail).
Qed.

Lemma ls_push : Writes CLevels.
Proof.
  intros k tail m r t Run.
  destruct (universe_list_read_then P AguaCheckerSourceData0000 k
    (skipHeads 1 (body (code CLevels))) (State m (localsInit (W 0 :: tail))) r t Run)
    as (pre & Heap & _ & Locals & Next).
  destruct (universe_list_push_prefix P (exec P k) (post CLevels) pre r t Next)
    as (mid & Mem & _ & _ & _ & Room & Tail).
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),(Locals 3%nat ltac:(lia)) in Mem.
  exact (AguaLPendingPinRecord.append CLevels k (post CLevels) mid r t m
    (written CLevels tail) _ _ Mem Room (length CLevels tail (or_intror eq_refl))
    (safe CLevels (or_intror eq_refl)) Tail).
Qed.

Definition originalConst := columnPackedPushBody 18 19 (W 18) (W 67108864) 60
  (mapS (lvF 10) (growCode 19 ExactPair)).
Lemma mapped : skipHeads 1 (body (code CConst)) = mapS constGrowthLocal originalConst.
Proof. reflexivity. Qed.
Lemma const_safe : suffix CConst (skipHeads 9 originalConst) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma const_push : Writes CConst.
Proof.
  intros k tail m r t Run.
  destruct (const_column_then P k AguaCheckerSourceData0000
    (skipHeads 1 (body (code CConst))) (State m (localsInit (W 0 :: tail))) r t Run)
    as (pre & Heap & _ & Locals & Next).
  rewrite mapped in Next.
  destruct (map_exec_success P (Datatypes.S k) constGrowthLocal originalConst pre r t
    const_growth_local_injective ltac:(rewrite exec_unroll; exact Next))
    as (last & Execution & Final & _).
  rewrite exec_unroll in Execution. rewrite Final.
  destruct (column_packed_push_prefix P (exec P k) (constructorSchema CConst)
    (W 67108864) 60 (skipHeads 9 originalConst) (pullLocals constGrowthLocal pre) r last
    (constructor_schema_wf CConst) eq_refl eq_refl Execution)
    as (mid & Mem & _ & _ & _ & _ & _ & _ & Room & Tail).
  cbn [pullLocals heap locals constGrowthLocal Nat.eqb Nat.leb andb] in Mem,Room.
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)) in Mem.
  exact (AguaLPendingPinRecord.append CConst k (skipHeads 9 originalConst) mid r last m
    (written CConst tail) _ _ Mem Room (length CConst tail (or_introl eq_refl))
    const_safe Tail).
Qed.

End AguaLPendingPinColumns.
Print Assumptions AguaLPendingPinColumns.sort_push
  AguaLPendingPinColumns.ls_push
  AguaLPendingPinColumns.mapped
  AguaLPendingPinColumns.const_safe
  AguaLPendingPinColumns.const_push.
