(** The scratch-tier counterpart of AguaLPendingPinRecord. The
    counter prefix and any actual rehash suffix preserve the low tier.
    Neither tier requires a correct hash layout to preserve old rows. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLProtectedArray
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaAppendReads AguaLArenaAppendOtherCount AguaLArenaAppendFields
  AguaLArenaAppendRecordRoom AguaLPendingPinRecord AguaLPendingPinWrites
  AguaLPendingPinPushes
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLProtectedArray
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaAppendReads AguaLArenaAppendOtherCount AguaLArenaAppendFields
  AguaLArenaAppendRecordRoom AguaLPendingPinRecord AguaLPendingPinWrites
  AguaLPendingPinPushes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerScratchRecord.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque U W add mul exec invoke AguaCheckerSourceProgram.
Definition high c m := U (count (constructorSchema c) m (W 1)).
Record Added c m t vs : Prop := {
  length_change : high c t = high c m \/ high c t = high c m + 1;
  original : forall i f, U i < high c m ->
    U f < U (recordWidth (constructorSchema c)) ->
    field (constructorSchema c) t (W 1) i f = field (constructorSchema c) m (W 1) i f;
  fresh : forall f, U f < U (recordWidth (constructorSchema c)) ->
    field (constructorSchema c) t (W 1) (count (constructorSchema c) m (W 1)) f =
    getD (W 0) vs (U f);
  persistent_count : count (constructorSchema c) t (W 0) = count (constructorSchema c) m (W 0);
  persistent_fields : forall i f, field (constructorSchema c) t (W 0) i f =
    field (constructorSchema c) m (W 0) i f
}.

Theorem append c k tail start r last m vs j q :
  heap start = appendRecord (constructorSchema c) m (W 1) vs j
    (count (constructorSchema c) m (W 1)) q ->
  PushRoom (constructorSchema c) m (W 1) ->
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
  assert (Small : high c m < 1073741824).
  { destruct Room as [Cap _]. unfold nodeCapacity in Cap. unfold high.
    destruct (wideRecords (constructorSchema c)); lia. }
  constructor.
  - unfold high. rewrite Counts,Mem.
    remember (count (constructorSchema c) m (W 1)) as n eqn:Old.
    unfold count. rewrite append_control by (exact WF || reflexivity).
    rewrite X64Words.eqb_refl. cbn [andb].
    destruct (bound (add (countAddress (constructorSchema c)) (W 1)) (words m (tier0 1))).
    + right. subst n. rewrite add_unsigned,one_unsigned,Z.mod_small; [reflexivity|].
      unfold high in Small. pose proof (U_range (count (constructorSchema c) m (W 1))).
      unfold wordModulus. lia.
    + left. subst n. reflexivity.
  - intros i f Index Field. rewrite Fields,Mem.
    unfold high in Index,Small.
    apply append_field_old; [exact WF|reflexivity|reflexivity|exact Small|lia|exact Field|lia|].
    right. intro Same. subst i. lia.
  - intros f Field. rewrite Fields,Mem. apply append_complete_field; assumption.
  - rewrite Counts,Mem. apply append_count_other; try exact WF; try reflexivity.
    intro E. apply (f_equal U) in E. rewrite one_unsigned,zero_unsigned in E. discriminate.
  - intros i f. rewrite Fields,Mem. unfold field,readWord.
    rewrite append_array_frame; [reflexivity| |apply schema_records_slots; exact WF
                                           |apply schema_records_control; exact WF].
    intro E. apply tier_array_injective in E; try reflexivity.
    apply (f_equal U) in E. rewrite one_unsigned,zero_unsigned in E. discriminate.
Qed.

Definition Start c k tail m r t :=
  step P (exec P k) (body (code c)) (State m (localsInit (W 1 :: tail))) = Ok (r,t).
Definition Writes c :=
  forall k tail m r t, Start c k tail m r t -> Added c m (heap t) (written c tail).

Lemma actual c fuel tail s replies t :
  Writes c ->
  invoke P (exec P fuel) (procedure c) (W 1 :: tail) s = Ok (replies,t) ->
  Added c (heap s) (heap t) (written c tail).
Proof.
  intros Prefix Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ (source c) Run)
    as (flag & last & Body & _ & Final). subst t.
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate Body|]. rewrite exec_unroll in Body.
  exact (Prefix k tail _ _ _ Body).
Qed.

End AguaLPendingWorkerScratchRecord.
