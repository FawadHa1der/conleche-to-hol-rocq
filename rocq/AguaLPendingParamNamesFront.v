(** Read the concrete dense lane or the selected live sparse
    slot. A decoded frontend table is independently sufficient. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLPendingParamNamesProbe AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead
  AguaLArenaMemoLayout AguaLArenaMemoFindFunction AguaLFrontDense AguaLFrontNameTable.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaMemoLayout AguaLArenaMemoFindFunction AguaLFrontDense AguaLFrontNameTable.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesFront.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition schema := MemoSchema 72 (W 64).
Definition Dense m i := U i < U (readWord m (tier0 1) (W 70)).
Definition Sparse m i slot steps :=
  U (readWord m (tier0 1) (W 70)) <= U i /\ i <> W 18446744073709551615 /\
  memoFindModel schema m i (W 0) = [W 1;slot;steps] /\
  AguaLPendingParamNamesProbe.Live schema m slot /\ memoKey1 schema m slot = i.
Definition Selected m i :=
  (Dense m i -> Named m (frontDenseRead m 64 i)) /\
  (forall slot steps, Sparse m i slot steps -> Named m (memoValue schema m slot)).
Definition Before m i :=
  (exists handles values, FrontNameTable m handles values) \/ Selected m i.
Local Opaque AguaCheckerSourceProgram W U ld64 exec invoke memoFindModel.
Lemma dense_or_sparse k i s vs t :
  Selected (heap s) i ->
  invoke P (exec P k) "name_get" [i] s = Ok (vs,t) -> Named (heap t) (hd (W 0) vs).
Proof.
  intros [Lane Live] Run. destruct (checker_name_get_complete _ _ _ _ _ Run) as [Same Which].
  subst t. destruct Which as [[Inside Out]|(Outside & Allowed & slot & steps & Found & Out)];subst vs.
  - exact (Lane Inside).
  - exact (Live slot steps (conj Outside (conj Allowed (conj Found
      (AguaLPendingParamNamesProbe.probe _ _ _ _ _ Found))))).
Qed.
Theorem read k i s vs t :
  Before (heap s) i ->
  invoke P (exec P k) "name_get" [i] s = Ok (vs,t) -> Named (heap t) (hd (W 0) vs).
Proof.
  intros [(handles & values & Table)|Physical] Run.
  - destruct (front_name_table_get P k "name_get" "nsp_find" s i vs t handles values
      checker_name_get_lookup checker_nsp_find_lookup Table Run)
      as (Same & h & name & Out & Small & Entry & fuel & Read).
    subst t vs. exists fuel,name. exact Read.
  - exact (dense_or_sparse _ _ _ _ _ Physical Run).
Qed.
End AguaLPendingParamNamesFront.
