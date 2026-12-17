(** Before entering a pi wrapper, only the corresponding physical
    table is required. CTL[1] is cleared by the wrapper. Other
    constructor columns and both raw row tables are still present. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaMemory AguaLArenaColumns
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaGrowHash
  AguaLArenaPairFields AguaLArenaStoreReflag AguaLArenaLevelStores
  AguaLPendingTempListPiZero AguaLPendingTempListPiMax
  AguaLPendingTempSuccBounds AguaLPendingTempIMaxBounds AguaLPendingTempParamBounds.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaMemory AguaLArenaColumns
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaPairContracts
  AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaGrowHash
  AguaLArenaPairFields AguaLArenaStoreReflag AguaLArenaLevelStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiStore.
Inductive Family := Zero | Succ | Max | IMax | Param.
Definition wrapper f := match f with
  | Zero => "pi_zero" | Succ => "pi_succ" | Max => "pi_max"
  | IMax => "pi_imax" | Param => "pi_param" end.
Definition Before f m : Prop := match f with
  | Zero => exists on p q, NullaryStore unit word LevelKind (constructorSchema CZero) m on p q
  | Succ => AguaLPendingTempSuccBounds.Store m
  | Max => AguaLPendingTempListPiMax.Store m
  | IMax => AguaLPendingTempIMaxBounds.Store m
  | Param => AguaLPendingTempParamBounds.Store m
  end.
Lemma stores graph m : LevelStores graph m -> forall f, Before f m.
Proof.
  intros (Z0 & U0 & M0 & I0 & P0) f. destruct f;cbn [Before].
  - do 3 eexists. exact Z0.
  - unfold AguaLPendingTempSuccBounds.Store. do 3 eexists. exact U0.
  - unfold AguaLPendingTempListPiMax.Store. do 3 eexists. exact M0.
  - unfold AguaLPendingTempIMaxBounds.Store. do 3 eexists. exact I0.
  - unfold AguaLPendingTempParamBounds.Store. do 3 eexists. exact P0.
Qed.
Definition Closed f m : Prop := match f with
  | Zero => AguaLPendingTempListPiZero.Closed m
  | _ => Before f m end.
Local Opaque W U set64.
Lemma column A I D fallback arr f m t tb :
  arr <> 1%nat -> ColumnRelation A I D fallback arr f m t tb ->
  ColumnRelation A I D fallback arr f (reflagMemory m (W 0)) t tb.
Proof.
  intros Apart [Length Read]. split;[exact Length|]. intros i x At.
  unfold readWord. rewrite reflag_words_other.
  - exact (Read i x At).
  - intro Eq. apply Apart. exact (f_equal AguaL.arr Eq).
Qed.
Lemma single schema m on p q :
  SchemaWF schema -> WordStore word LevelKind schema fnvWord m on p q ->
  WordStore word LevelKind schema fnvWord (reflagMemory m (W 0))
    (negb (X64Words.eqb (W 0) (W 0))) p q.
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
  PackedColumnStore word LevelKind schema col (W 0) (fun z=>z) fnvPair (reflagMemory m (W 0))
    (negb (X64Words.eqb (W 0) (W 0))) p q.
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
Theorem cleared f m : Before f m -> Closed f (reflagMemory m (W 0)).
Proof.
  destruct f;intros (on & p & q & H).
  - exists p,q. unfold NullaryStore.
    replace false with (negb (X64Words.eqb (W 0) (W 0))) by (rewrite X64Words.eqb_refl;reflexivity).
    eapply exact_reflag_store with(on:=on).
    + apply constructor_schema_wf.
    + intros. exact I.
    + intros. reflexivity.
    + intros. assumption.
    + exact H.
  - exists (negb (X64Words.eqb (W 0) (W 0))),p,q.
    destruct H as [Base [Lo Hi]]. split.
    + exact (single _ _ _ _ _ (constructor_schema_wf CSucc) Base).
    + split;apply column;[discriminate|exact Lo|discriminate|exact Hi].
  - exists (negb (X64Words.eqb (W 0) (W 0))),p,q.
    exact (pair _ 56 _ _ _ _ (constructor_schema_wf CMax) ltac:(discriminate) H).
  - exists (negb (X64Words.eqb (W 0) (W 0))),p,q.
    exact (pair _ 57 _ _ _ _ (constructor_schema_wf CIMax) ltac:(discriminate) H).
  - exists (negb (X64Words.eqb (W 0) (W 0))),p,q.
    exact (single _ _ _ _ _ (constructor_schema_wf CParam) H).
Qed.
End AguaLPendingTempListPiStore.
Print Assumptions AguaLPendingTempListPiStore.stores
  AguaLPendingTempListPiStore.cleared.
