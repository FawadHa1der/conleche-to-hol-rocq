(** A real append prefix followed by any checked growth suffix. The
    persistent count can change only by one. No initial layout or hash-slot
    invariant is needed for these row observations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLProtectedArray AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaAppendReads AguaLArenaAppendOtherCount AguaLArenaAppendFields
  AguaLArenaAppendRecordRoom
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLProtectedArray AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaAppendReads AguaLArenaAppendOtherCount AguaLArenaAppendFields
  AguaLArenaAppendRecordRoom.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinRecord.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque U W add mul exec invoke AguaCheckerSourceProgram.
Definition size c m := U (count (constructorSchema c) m (W 0)).
Record Added c m t vs : Prop := {
  length_change : size c t = size c m \/ size c t = size c m + 1;
  original : forall i f, U i < size c m ->
    U f < U (recordWidth (constructorSchema c)) ->
    field (constructorSchema c) t (W 0) i f = field (constructorSchema c) m (W 0) i f;
  fresh : forall f, U f < U (recordWidth (constructorSchema c)) ->
    field (constructorSchema c) t (W 0) (count (constructorSchema c) m (W 0)) f =
    getD (W 0) vs (U f);
  scratch_count : count (constructorSchema c) t (W 1) = count (constructorSchema c) m (W 1);
  scratch_fields : forall i f, field (constructorSchema c) t (W 1) i f =
    field (constructorSchema c) m (W 1) i f
}.

Definition suffix c body :=
  arraySafeb 1 (fun _ => false) body &&
  arraySafeb (recordArray (constructorSchema c)) (fun _ => false) body.

Lemma unchanged a k tail start r last :
  arraySafeb a (fun _ => false) tail = true ->
  step P (exec P k) tail start = Ok (r,last) -> ArrayPreserved a start last.
Proof.
  intros Safe Run.
  assert (Closed : ArrayClosed a (fun _ => false) P)
    by (intros name fd Bad; discriminate).
  apply (exec_array_preserved _ _ _ (Datatypes.S k) Closed tail start r last Safe).
  rewrite exec_unroll. exact Run.
Qed.

Theorem append c k tail start r last m vs j q :
  heap start = appendRecord (constructorSchema c) m (W 0) vs j
    (count (constructorSchema c) m (W 0)) q ->
  PushRoom (constructorSchema c) m (W 0) ->
  Z.of_nat (List.length vs) = U (recordWidth (constructorSchema c)) ->
  suffix c tail = true ->
  step P (exec P k) tail start = Ok (r,last) ->
  Added c m (heap last) vs.
Proof.
  intros Mem Room Length Safe Run. unfold suffix in Safe.
  apply andb_true_iff in Safe as [Ctl Rec].
  pose proof (unchanged _ _ _ _ _ _ Ctl Run (tier0 1) eq_refl) as Control.
  pose proof (unchanged _ _ _ _ _ _ Rec Run) as Records.
  pose proof (constructor_schema_wf c) as WF.
  assert (Counts : forall u, count (constructorSchema c) (heap last) u =
    count (constructorSchema c) (heap start) u).
  { intro u. unfold count,readWord. rewrite Control. reflexivity. }
  assert (Fields : forall u i f, field (constructorSchema c) (heap last) u i f =
    field (constructorSchema c) (heap start) u i f).
  { intros u i f. unfold field,readWord.
    rewrite (Records (tierA (recordArray (constructorSchema c)) u) eq_refl). reflexivity. }
  assert (Small : size c m < 1073741824).
  { destruct Room as [Cap _]. unfold nodeCapacity in Cap. unfold size.
    destruct (wideRecords (constructorSchema c)); lia. }
  constructor.
  - unfold size. rewrite Counts,Mem.
    remember (count (constructorSchema c) m (W 0)) as n eqn:Old.
    unfold count. rewrite append_control by (exact WF || reflexivity).
    rewrite X64Words.eqb_refl. cbn [andb].
    destruct (bound (add (countAddress (constructorSchema c)) (W 0)) (words m (tier0 1))).
    + right. subst n. rewrite add_unsigned,one_unsigned,Z.mod_small; [reflexivity|].
      unfold size in Small. pose proof (U_range (count (constructorSchema c) m (W 0))).
      unfold wordModulus. lia.
    + left. subst n. reflexivity.
  - intros i f Index Field. rewrite Fields,Mem.
    unfold size in Index,Small.
    apply append_field_old; [exact WF|reflexivity|reflexivity|exact Small|lia|exact Field|lia|].
    right. intro Same. subst i. lia.
  - intros f Field. rewrite Fields,Mem. apply append_complete_field; assumption.
  - rewrite Counts,Mem. apply append_count_other; try exact WF; try reflexivity.
    intro E. apply (f_equal U) in E. rewrite zero_unsigned,one_unsigned in E. discriminate.
  - intros i f. rewrite Fields,Mem. unfold field,readWord.
    rewrite append_array_frame; [reflexivity| |apply schema_records_slots; exact WF
                                           |apply schema_records_control; exact WF].
    intro E. apply tier_array_injective in E; try reflexivity.
    apply (f_equal U) in E. rewrite one_unsigned,zero_unsigned in E. discriminate.
Qed.

End AguaLPendingPinRecord.
Print Assumptions AguaLPendingPinRecord.unchanged
  AguaLPendingPinRecord.append.
