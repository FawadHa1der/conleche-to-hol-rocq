(** The first persistent string append. The occupied marker and hash go
    to words 6 and 7 of the slot array. The record count becomes 1, so
    the original growth branch is present but its guard is false. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiBinaryValues
  AguaLCheckLoadedNanonFind AguaLCheckLoadedNanonPush AguaLArenaWriteRecord
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend
  AguaLArenaStringPushCode AguaLArenaStringPushHead AguaLArenaStringPushSlot
  AguaLArenaStringPushInsert AguaLArenaStringPushMemory
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerSourcePart038
  X64RomCommitSource X64NstrHash X64NstrReads.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiBinaryValues
  AguaLCheckLoadedNanonFind AguaLCheckLoadedNanonPush AguaLArenaWriteRecord
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend
  AguaLArenaStringPushCode AguaLArenaStringPushHead AguaLArenaStringPushSlot
  AguaLArenaStringPushInsert AguaLArenaStringPushMemory
  X64RomCommitSource X64NstrHash X64NstrReads.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrPush.

Lemma push_definition : AguaCheckerSourceFn1222 = completeStringPush.
Proof. vm_compute. reflexivity. Qed.
Lemma push_lookup :
  lookup AguaCheckerSourceProgram "nstr_push" = Some completeStringPush.
Proof. rewrite <- push_definition. reflexivity. Qed.
Lemma record_room :
  evalCmp Ult (W (abiSizeZ checkerTable (tier0 35))) (W 4) = false.
Proof. vm_compute. reflexivity. Qed.

Definition pushArgs := [W 0;W 0;W 0;W 2;nstrEq;W 2].
Definition pushStart m := State m (localsInit pushArgs).
Definition counted m := stringPushHeadState (pushStart m) (W 0) (W 0).
Definition recorded m := stringPushRecordState (counted m).
Definition occupied m := stringPushSlotState (recorded m) (W 0) (W 0).
Definition inserted m := stringPushInsertState (counted m) (W 0) (W 0).
Definition nstrPushed input pins := heap (inserted (advancedHeap input pins)).

Local Opaque advancedHeap nstrEq AguaCheckerSourceProgram checkerTable.
Lemma push_bounds input pins :
  let m := advancedHeap input pins in
  bound (W 0) (words m (tier0 35)) = true /\
  bound (W 1) (words m (tier0 35)) = true /\
  bound (W 2) (words m (tier0 35)) = true /\
  bound (W 3) (words m (tier0 35)) = true /\
  bound (W 6) (words m (tier0 36)) = true /\
  bound (W 7) (words m (tier0 36)) = true /\
  bound (W 36) (words m (tier0 1)) = true.
Proof.
  cbn zeta. unfold bound. rewrite !advanced_size, (proj2 nanon_sizes).
  destruct nstr_room as [Record Slots].
  change (U (W 0)) with 0. change (U (W 1)) with 1.
  change (U (W 2)) with 2. change (U (W 3)) with 3.
  change (U (W 6)) with 6. change (U (W 7)) with 7.
  change (U (W 36)) with 36.
  repeat split; apply Z.ltb_lt; lia.
Qed.

Lemma record_reads input pins :
  let m := heap (recorded (advancedHeap input pins)) in
  ld64 m (tier0 36) (W 1) = Ok (W 0) /\ ld64 m (tier0 1) (W 62) = Ok (W 0).
Proof.
  destruct (find_reads input pins) as [_ [Offset [Generation _]]].
  change (let m := set64 (set64 (set64 (set64 (advancedHeap input pins)
    (tier0 35) (W 0) (W 0)) (tier0 35) (W 1) (W 0))
    (tier0 35) (W 2) (W 2)) (tier0 35) (W 3) nstrEq in
    ld64 m (tier0 36) (W 1) = Ok (W 0) /\ ld64 m (tier0 1) (W 62) = Ok (W 0)).
  cbn zeta. unfold ld64. split; rewrite !words_set64_other by discriminate.
  - exact Offset.
  - exact Generation.
Qed.

Theorem nstr_append input pins :
  nstrPushed input pins = appendRecord (constructorSchema CStr)
    (advancedHeap input pins) (W 0) [W 0;W 0;W 2;nstrEq] (W 2) (W 0) nstrEq.
Proof.
  destruct (record_reads input pins) as [Offset Generation].
  exact (string_push_memory (pushStart (advancedHeap input pins))
    (W 0) (W 0) (W 0) (W 0)
    (checked_load_some _ _ _ _ Offset) (checked_load_some _ _ _ _ Generation)).
Qed.

Lemma advanced_room input pins :
  evalCmp Ult (len64 (advancedHeap input pins) (tier0 35)) (W 4) = false.
Proof. unfold len64. rewrite advanced_size. exact record_room. Qed.

Local Opaque ld64 bound len64 set64.
Lemma push_head p k tail s :
  ld64 (heap s) (tier0 1) (add (W 36) (locals s 0)) = Ok (W 0) ->
  evalCmp Ult (len64 (heap s) (tierA 35 (locals s 0))) (W 4) = false ->
  ld64 (heap s) (tierA 36 (locals s 0)) (W 0) = Ok (W 0) ->
  step p k (stringPushHead tail) s =
    step p k tail (stringPushHeadState s (W 0) (W 0)).
Proof.
  intros Count Room Header. unfold stringPushHead. cbn [step evalE bind evalBin].
  rewrite Count. cbn [bind setLoc heap locals Nat.eqb evalC evalE step].
  assert (Cap : evalCmp Ule (W 67108864) (W 0) = false) by reflexivity.
  rewrite Cap. cbn [bind step evalE evalC setLoc heap locals Nat.eqb evalBin].
  change (mul (add (W 0) (W 1)) (W 4)) with (W 4).
  rewrite Room. cbn [bind step evalE setLoc heap locals Nat.eqb].
  rewrite Header. reflexivity.
Qed.

Lemma push_slot p k s :
  ld64 (heap s) (tierA 36 (locals s 0)) (W 1) = Ok (W 0) ->
  ld64 (heap s) (tier0 1) (W 62) = Ok (W 0) ->
  bound (stringPushSlotAddress s (W 0)) (words (heap s) (tierA 36 (locals s 0))) = true ->
  bound (add (stringPushSlotAddress s (W 0)) (W 1))
    (words (heap s) (tierA 36 (locals s 0))) = true ->
  step p k stringPushSlot s = Ok (Normal,stringPushSlotState s (W 0) (W 0)).
Proof.
  intros Offset Generation First Second. unfold stringPushSlot.
  cbn [step evalE evalBin bind]. rewrite Offset.
  cbn [bind setLoc heap locals Nat.eqb step evalE evalBin]. rewrite Generation.
  cbn [bind evalBin]. unfold stringPushSlotAddress in First,Second. rewrite First.
  cbn [bind step evalE evalBin setHeap heap locals setLoc Nat.eqb].
  rewrite bound_after_write, Second. reflexivity.
Qed.

Definition countRoom s :=
  bound (evalBin BAdd (W 36) (evalBin BAnd (locals s 0) (W 1)))
    (words (heap s) (tier0 1)) = true.
Local Opaque stringPushSlot.
Lemma push_insert p k tail s :
  bound (locals s 7) (words (heap s) (tierA 35 (locals s 0))) = true ->
  bound (add (locals s 7) (W 1)) (words (heap s) (tierA 35 (locals s 0))) = true ->
  bound (add (locals s 7) (W 2)) (words (heap s) (tierA 35 (locals s 0))) = true ->
  bound (add (locals s 7) (W 3)) (words (heap s) (tierA 35 (locals s 0))) = true ->
  step p k stringPushSlot (stringPushRecordState s) =
    Ok (Normal,stringPushSlotState (stringPushRecordState s) (W 0) (W 0)) ->
  countRoom (stringPushSlotState (stringPushRecordState s) (W 0) (W 0)) ->
  step p k (stringPushInsert tail) s =
    step p k tail (stringPushInsertState s (W 0) (W 0)).
Proof.
  intros F0 F1 F2 F3 Slot Control. unfold stringPushInsert.
  cbn [step evalE evalBin bind]. rewrite F0.
  cbn [bind step evalE evalBin setHeap heap locals]. rewrite bound_after_write, F1.
  cbn [bind step evalE evalBin setHeap heap locals]. rewrite !bound_after_write, F2.
  cbn [bind step evalE evalBin setHeap heap locals]. rewrite !bound_after_write, F3.
  cbn [bind step evalE stringPushHash].
  match goal with |- context [step p k stringPushSlot ?mid] =>
    change (step p k stringPushSlot mid) with (step p k stringPushSlot (stringPushRecordState s))
  end.
  (* Re-enter the final checked store at the syntax level. The earlier
     record reductions have already simplified evalBin under the Seq. *)
  assert (Count : forall t, countRoom t ->
    step p k (Seq (St64 1 (Binary BAdd (Const (W 36))
      (Binary BAnd (Var 0) (Const (W 1))))
      (Binary BAdd (Var 6) (Const (W 1)))) tail) t =
    step p k tail (setHeap t (set64 (heap t) (tier0 1)
      (evalBin BAdd (W 36) (evalBin BAnd (locals t 0) (W 1)))
      (evalBin BAdd (locals t 6) (W 1))))).
  { intros t Fit. unfold countRoom in Fit. cbn [step evalE bind].
    rewrite Fit. reflexivity. }
  rewrite Slot. exact (Count _ Control).
Qed.

Lemma pushed_bounds input pins :
  let m := advancedHeap input pins in
  bound (W 6) (words (heap (recorded m)) (tier0 36)) = true /\
  bound (W 7) (words (heap (recorded m)) (tier0 36)) = true /\
  countRoom (occupied m).
Proof.
  destruct (push_bounds input pins) as [_ [_ [_ [_ [First [Second Count]]]]]].
  pose (m := advancedHeap input pins).
  pose (r := set64 (set64 (set64 (set64 m (tier0 35) (W 0) (W 0))
    (tier0 35) (W 1) (W 0)) (tier0 35) (W 2) (W 2)) (tier0 35) (W 3) nstrEq).
  change (bound (W 6) (words r (tier0 36)) = true /\
    bound (W 7) (words r (tier0 36)) = true /\
    bound (W 36) (words (set64 (set64 r (tier0 36) (W 6) (W 1))
      (tier0 36) (W 7) nstrEq) (tier0 1)) = true).
  unfold r. rewrite !bound_after_write. exact (conj First (conj Second Count)).
Qed.

Theorem push_body p k input pins growth :
  let m := advancedHeap input pins in
  step p k (stringPushBody growth) (pushStart m) = Ok (Returned [W 0],inserted m).
Proof.
  intro m.
  destruct (find_reads input pins) as [Header _].
  destruct (record_reads input pins) as [Offset Generation].
  destruct (push_bounds input pins) as [F0 [F1 [F2 [F3 _]]]].
  destruct (pushed_bounds input pins) as [First [Second Control]].
  assert (Slot : step p k stringPushSlot (recorded m) = Ok (Normal,occupied m)).
  { exact (push_slot p k (recorded m) Offset Generation First Second). }
  unfold stringPushBody.
  rewrite (push_head p k _ (pushStart m) (count_zero input pins)
    (advanced_room input pins) Header).
  fold (counted m). rewrite (push_insert p k _ (counted m) F0 F1 F2 F3 Slot Control).
  reflexivity.
Qed.

Theorem invoke_push input pins k loc :
  let m := advancedHeap input pins in
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
    "nstr_push" pushArgs (State m loc) =
    Ok ([W 0],State (nstrPushed input pins) loc).
Proof.
  cbn zeta. unfold invoke. rewrite push_lookup, exec_unroll.
  cbn [body completeStringPush exactStringPush heap].
  fold (pushStart (advancedHeap input pins)).
  rewrite push_body. reflexivity.
Qed.
End X64NstrPush.
Print Assumptions X64NstrPush.nstr_append
  X64NstrPush.push_body
  X64NstrPush.invoke_push.
