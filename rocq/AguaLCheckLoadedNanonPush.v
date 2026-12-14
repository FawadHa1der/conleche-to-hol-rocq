(** The empty persistent probe chose j = 7. Execute the actual nanon_push
    at that index, checking the record, both slot words and the counter.
    The retained growth branch is unreachable on this first insertion. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
  AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLCheckLoadedNanonFind AguaLArenaSchemas AguaLArenaWriteRecord AguaLArenaAppend
  AguaLArenaNullaryPushCode AguaLArenaNullaryPushHead AguaLArenaNullaryPushSlot
  AguaLArenaNullaryPushInsert AguaLArenaNullaryPushMemory AguaCheckerTable
  AguaCheckerNullaryPush AguaCheckerInlinedPart032 AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
  AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLCheckLoadedNanonFind AguaLArenaSchemas AguaLArenaWriteRecord AguaLArenaAppend
  AguaLArenaNullaryPushCode AguaLArenaNullaryPushHead AguaLArenaNullaryPushSlot
  AguaLArenaNullaryPushInsert AguaLArenaNullaryPushMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedNanonPush.

Definition nanonGrowth := checker_nanon_push_growth.
Lemma nanon_push_definition :
  AguaCheckerInlinedFn1053 = exactNullaryPush 33 34 (W 34) nanonGrowth.
Proof. unfold nanonGrowth. rewrite <- checker_nanon_push_definition. reflexivity. Qed.
Lemma nanon_push_lookup :
  lookup AguaCheckerInlinedProgram "nanon_push" =
    Some (exactNullaryPush 33 34 (W 34) nanonGrowth).
Proof. rewrite <- nanon_push_definition. reflexivity. Qed.
Lemma nanon_record_size : abiSizeZ checkerTable (tier0 33) = 4294967296.
Proof. vm_compute. reflexivity. Qed.

Local Opaque Nat.pow abiSz abiWords checkerTable AguaCheckerInlinedProgram
  presized nanonGrowth.

Definition nanonPushStart m := State m (localsInit [W 0;W 7]).
Definition nanonHead m := pushHeadState (nanonPushStart m) (W 0) (W 0).
Definition nanonRecord m := pushRecordState 33 (nanonHead m).
Definition nanonInserted m := pushInsertState 33 34 (W 34) (nanonHead m) (W 0) (W 0).
Definition nanonPushed input pins :=
  set64 (set64 (set64 (set64 (presized input pins)
    (tier0 33) (W 0) (W 0)) (tier0 34) (W 16) (W 1))
    (tier0 34) (W 17) (W 0)) (tier0 1) (W 34) (W 1).

Lemma presized_bound input pins a i :
  U i < abiSizeZ checkerTable a ->
  bound i (words (presized input pins) a) = true.
Proof.
  intro Fit. unfold bound. apply Z.ltb_lt.
  rewrite (header_sizes (presized_frame input pins) a).
  change (U i < Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable a)))).
  now rewrite repeat_length, <- abi_size_binary.
Qed.

Lemma nanon_push_bounds input pins :
  let m := presized input pins in
  bound (W 0) (words m (tier0 33)) = true /\
  bound (W 16) (words m (tier0 34)) = true /\
  bound (W 17) (words m (tier0 34)) = true /\
  bound (W 34) (words m (tier0 1)) = true.
Proof.
  cbn zeta. destruct nanon_sizes as [Slots Controls].
  split; [|split; [|split]]; apply presized_bound.
  - rewrite nanon_record_size. reflexivity.
  - rewrite Slots. reflexivity.
  - rewrite Slots. reflexivity.
  - rewrite Controls. reflexivity.
Qed.

Lemma bound_after_write m a i v b j :
  bound j (words (set64 m a i v) b) = bound j (words m b).
Proof. unfold bound. now rewrite size_set64. Qed.

Lemma nanon_count input pins :
  ld64 (presized input pins) (tier0 1) (W 34) = Ok (W 0).
Proof.
  apply presized_zero_read.
  - cbn [In]. unfold tier0. intuition discriminate.
  - rewrite (proj2 nanon_sizes). reflexivity.
Qed.

(** Both reads in the slot code are made after the record store. *)
Lemma nanon_record_reads input pins :
  let m := heap (nanonRecord (presized input pins)) in
  ld64 m (tier0 34) (W 1) = Ok (W 0) /\
  ld64 m (tier0 1) (W 62) = Ok (W 0).
Proof.
  destruct (nanon_reads input pins) as [_ [Offset [Generation _]]].
  change (let m := set64 (presized input pins) (tier0 33) (W 0) (W 0) in
    ld64 m (tier0 34) (W 1) = Ok (W 0) /\ ld64 m (tier0 1) (W 62) = Ok (W 0)).
  cbn zeta. unfold ld64. split; rewrite words_set64_other by discriminate.
  - exact Offset.
  - exact Generation.
Qed.

Lemma checked_load_some m a i v :
  ld64 m a i = Ok v -> getZ (words m a) (U i) = Some v.
Proof.
  unfold ld64, checked. destruct (getZ (words m a) (U i)) as [x|]; [|discriminate].
  intro E. injection E as E. now subst x.
Qed.

Local Opaque ld64 bound len64 set64.
Lemma nanon_pushed_heap input pins :
  heap (nanonInserted (presized input pins)) = nanonPushed input pins.
Proof. reflexivity. Qed.

Theorem nanon_pushed_append input pins :
  nanonPushed input pins =
    appendRecord (constructorSchema CAnon) (presized input pins)
      (W 0) [W 0] (W 7) (W 0) (W 0).
Proof.
  rewrite <- nanon_pushed_heap.
  destruct (nanon_record_reads input pins) as [Offset Generation].
  exact (nullary_push_memory (constructorSchema CAnon)
    (nanonPushStart (presized input pins)) (W 0) (W 0) (W 0) (W 0)
    (constructor_schema_wf CAnon) eq_refl
    (checked_load_some _ _ _ _ Offset) (checked_load_some _ _ _ _ Generation)).
Qed.

Lemma nanon_push_head p k tail s :
  ld64 (heap s) (tier0 1) (add (W 34) (locals s 0)) = Ok (W 0) ->
  evalCmp Ule (len64 (heap s) (tierA 33 (locals s 0))) (W 0) = false ->
  ld64 (heap s) (tierA 34 (locals s 0)) (W 0) = Ok (W 0) ->
  step p k (nullaryPushHead 33 34 (W 34) tail) s =
    step p k tail (pushHeadState s (W 0) (W 0)).
Proof.
  intros Count Room Header. unfold nullaryPushHead. cbn [step evalE bind evalBin].
  rewrite Count. cbn [bind setLoc heap locals Nat.eqb evalC evalE step].
  assert (Cap : evalCmp Ule (W 67108864) (W 0) = false) by reflexivity.
  rewrite Cap. cbn [bind step evalE evalC setLoc heap locals Nat.eqb].
  rewrite Room. cbn [bind step evalE setLoc heap locals Nat.eqb].
  rewrite Header. reflexivity.
Qed.

Lemma nanon_push_slot p k s :
  ld64 (heap s) (tierA 34 (locals s 0)) (W 1) = Ok (W 0) ->
  ld64 (heap s) (tier0 1) (W 62) = Ok (W 0) ->
  bound (pushSlotAddress s (W 0)) (words (heap s) (tierA 34 (locals s 0))) = true ->
  bound (add (pushSlotAddress s (W 0)) (W 1))
    (words (heap s) (tierA 34 (locals s 0))) = true ->
  step p k (nullaryPushSlot 34) s = Ok (Normal,pushSlotState 34 s (W 0) (W 0)).
Proof.
  intros Offset Generation First Second. unfold nullaryPushSlot.
  cbn [step evalE evalBin bind]. rewrite Offset.
  cbn [bind setLoc heap locals Nat.eqb step evalE evalBin]. rewrite Generation.
  cbn [bind evalBin]. unfold pushSlotAddress in First,Second. rewrite First.
  cbn [bind step evalE evalBin setHeap heap locals setLoc Nat.eqb].
  rewrite bound_after_write, Second. reflexivity.
Qed.

Definition counterRoom s :=
  bound (evalBin BAdd (W 34) (evalBin BAnd (locals s 0) (W 1)))
    (words (heap s) (tier0 1)) = true.
Local Opaque nullaryPushSlot.
Lemma nanon_push_insert p k tail s :
  bound (locals s 3) (words (heap s) (tierA 33 (locals s 0))) = true ->
  step p k (nullaryPushSlot 34) (pushRecordState 33 s) =
    Ok (Normal,pushSlotState 34 (pushRecordState 33 s) (W 0) (W 0)) ->
  counterRoom (pushSlotState 34 (pushRecordState 33 s) (W 0) (W 0)) ->
  step p k (nullaryPushInsert 33 34 (W 34) tail) s =
    step p k tail (pushInsertState 33 34 (W 34) s (W 0) (W 0)).
Proof.
  intros RecordFit Slot Control. unfold nullaryPushInsert. cbn [step evalE bind].
  rewrite RecordFit. cbn [bind step evalE]. fold (pushRecordState 33 s).
  rewrite Slot. cbn [bind step evalE]. unfold counterRoom in Control.
  rewrite Control. reflexivity.
Qed.

Theorem nanon_push_body p k input pins growth :
  let m := presized input pins in
  step p k (nullaryPushBody 33 34 (W 34) growth) (nanonPushStart m) =
    Ok (Returned [W 0],nanonInserted m).
Proof.
  cbn zeta. destruct (nanon_reads input pins) as [Header _].
  destruct (nanon_record_reads input pins) as [Offset Generation].
  destruct (nanon_push_bounds input pins) as [RecordFit [First [Second CountFit]]].
  assert (Room : evalCmp Ule (len64 (presized input pins) (tier0 33)) (W 0) = false).
  { rewrite presized_length. unfold binaryLength. rewrite nanon_record_size. reflexivity. }
  assert (Slot : step p k (nullaryPushSlot 34) (nanonRecord (presized input pins)) =
    Ok (Normal,pushSlotState 34 (nanonRecord (presized input pins)) (W 0) (W 0))).
  { apply nanon_push_slot; [exact Offset|exact Generation| |].
    - change (bound (W 16) (words (set64 (presized input pins)
        (tier0 33) (W 0) (W 0)) (tier0 34)) = true).
      now rewrite bound_after_write.
    - change (bound (W 17) (words (set64 (presized input pins)
        (tier0 33) (W 0) (W 0)) (tier0 34)) = true).
      now rewrite bound_after_write. }
  assert (Control : counterRoom (pushSlotState 34 (nanonRecord (presized input pins))
    (W 0) (W 0))).
  { change (bound (W 34) (words (set64 (set64 (set64 (presized input pins)
      (tier0 33) (W 0) (W 0)) (tier0 34) (W 16) (W 1))
      (tier0 34) (W 17) (W 0)) (tier0 1)) = true).
    now rewrite !bound_after_write. }
  unfold nullaryPushBody.
  rewrite (nanon_push_head p k _ (nanonPushStart (presized input pins))
    (nanon_count input pins) Room Header).
  fold (nanonHead (presized input pins)).
  rewrite (nanon_push_insert p k _ (nanonHead (presized input pins)) RecordFit Slot Control).
  reflexivity.
Qed.

Theorem invoke_nanon_push input pins k ls :
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "nanon_push" [W 0;W 7] (State (presized input pins) ls) =
  Ok ([W 0],State (nanonPushed input pins) ls).
Proof.
  unfold invoke. rewrite nanon_push_lookup, exec_unroll.
  cbn [body exactNullaryPush heap]. fold (nanonPushStart (presized input pins)).
  rewrite nanon_push_body. cbn [bind retVal locals]. now rewrite nanon_pushed_heap.
Qed.

Theorem run_nanon_push input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S k) "nanon_push"
    [W 0;W 7] (presized input pins) =
  Ok ([W 0],nanonPushed input pins).
Proof. unfold run. rewrite invoke_nanon_push. reflexivity. Qed.

End AguaLCheckLoadedNanonPush.
Print Assumptions AguaLCheckLoadedNanonPush.nanon_push_lookup.
Print Assumptions AguaLCheckLoadedNanonPush.nanon_pushed_append.
Print Assumptions AguaLCheckLoadedNanonPush.invoke_nanon_push.
Print Assumptions AguaLCheckLoadedNanonPush.run_nanon_push.
