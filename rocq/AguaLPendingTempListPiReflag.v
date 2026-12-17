(** A pi wrapper clears and then restores CTL[1]. Reflag every
    level table for either physical word, preserving the same rows
    and metadata. The specialized clearing proof is in PiStore. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaMemory AguaLArenaColumns
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaGrowHash
  AguaLArenaPairFields AguaLArenaStoreReflag AguaLArenaLevelStores
  AguaLPendingTempListPiZero AguaLPendingTempListPiMax
  AguaLPendingTempSuccBounds AguaLPendingTempIMaxBounds AguaLPendingTempParamBounds
  AguaLPendingTempListPiStore AguaLPendingTempListPiTables.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaMemory AguaLArenaColumns
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaGrowHash
  AguaLArenaPairFields AguaLArenaStoreReflag AguaLArenaLevelStores
  AguaLPendingTempListPiStore AguaLPendingTempListPiTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiReflag.
Section Reflag.
Variable flag : word.
Local Opaque W U set64.
Lemma column A I D fallback arr f m t tb :
  arr <> 1%nat -> ColumnRelation A I D fallback arr f m t tb ->
  ColumnRelation A I D fallback arr f (reflagMemory m flag) t tb.
Proof.
  intros Apart [Length Read]. split;[exact Length|]. intros i x At.
  unfold readWord. rewrite reflag_words_other.
  - exact (Read i x At).
  - intro Eq. apply Apart. exact (f_equal AguaL.arr Eq).
Qed.
Lemma single schema m on p q :
  SchemaWF schema -> WordStore word LevelKind schema fnvWord m on p q ->
  WordStore word LevelKind schema fnvWord (reflagMemory m flag)
    (negb (X64Words.eqb flag (W 0))) p q.
Proof.
  intros WF H. unfold WordStore. eapply exact_reflag_store with (on:=on).
  - exact WF.
  - intros t i x Value. rewrite reflag_field by exact WF. exact Value.
  - intros t i. rewrite reflag_field by exact WF. reflexivity.
  - intros t i x Value. rewrite reflag_field by exact WF. exact Value.
  - exact H.
Qed.
Lemma pair schema col m on p q :
  SchemaWF schema -> col <> 1%nat ->
  PackedColumnStore word LevelKind schema col (W 0) (fun z=>z) fnvPair m on p q ->
  PackedColumnStore word LevelKind schema col (W 0) (fun z=>z) fnvPair (reflagMemory m flag)
    (negb (X64Words.eqb flag (W 0))) p q.
Proof.
  intros WF Apart [H [Lo Hi]]. split.
  - unfold PairStore. eapply exact_reflag_store with (on:=on).
    + exact WF.
    + intros t i x Value. unfold packedFieldLow,packedFieldHigh.
      rewrite reflag_field by exact WF. exact Value.
    + intros t i. unfold packedFieldLow,packedFieldHigh.
      rewrite reflag_field by exact WF. reflexivity.
    + intros t i x Value. unfold packedFieldLow,packedFieldHigh.
      rewrite reflag_field by exact WF. exact Value.
    + exact H.
  - split;apply column;assumption.
Qed.
Theorem preserve m : Live m -> Live (reflagMemory m flag).
Proof.
  intros Start f. specialize (Start f). destruct f;destruct Start as (on & p & q & H).
  - exists (negb (X64Words.eqb flag (W 0))),p,q. unfold NullaryStore.
    eapply exact_reflag_store with(on:=on).
    + apply constructor_schema_wf.
    + intros. exact I.
    + intros. reflexivity.
    + intros. assumption.
    + exact H.
  - exists (negb (X64Words.eqb flag (W 0))),p,q.
    destruct H as [Base [Lo Hi]]. split.
    + exact (single _ _ _ _ _ (constructor_schema_wf CSucc) Base).
    + split;apply column;[discriminate|exact Lo|discriminate|exact Hi].
  - exists (negb (X64Words.eqb flag (W 0))),p,q.
    exact (pair _ 56 _ _ _ _ (constructor_schema_wf CMax) ltac:(discriminate) H).
  - exists (negb (X64Words.eqb flag (W 0))),p,q.
    exact (pair _ 57 _ _ _ _ (constructor_schema_wf CIMax) ltac:(discriminate) H).
  - exists (negb (X64Words.eqb flag (W 0))),p,q.
    exact (single _ _ _ _ _ (constructor_schema_wf CParam) H).
Qed.
End Reflag.
End AguaLPendingTempListPiReflag.
Print Assumptions AguaLPendingTempListPiReflag.preserve.
