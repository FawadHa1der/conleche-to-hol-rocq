(** Propagate the actual code frames, stack slots and source equations
    from presize_tables into the first rom_names_to call. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Abi X64CallHoare X64CheckModeFrame
  X64CheckerTrampoline X64DriverCapReturn X64CheckAPinBytes X64PinObservation
  X64PinLoopExit X64PresizeFrame X64PresizeState X64PresizeRun X64DriverPresize
  X64InternCallBytes X64InternEntryBytes X64InternEntrySteps X64DriverInternCall
  X64DriverRomNames X64RomNamesBytes X64RomNamesHead X64DriverRomBlock
  X64RomPairFrame X64CheckAOuter X64CheckAPresize
  X64InternNumericBytes X64InternNumericSteps X64DriverNumericPins
  AguaLStackFrames AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall
  AguaLCheckLoadedCapacity AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaL AguaLProgramRun AguaCheckerInlinedProgram AguaCheckerTable.
Import ListNotations X64Words X64 X64Abi X64CallHoare X64CheckModeFrame
  X64CheckerTrampoline X64DriverCapReturn X64CheckAPinBytes X64PinObservation
  X64PinLoopExit X64PresizeFrame X64PresizeState X64PresizeRun X64DriverPresize
  X64InternCallBytes X64InternEntryBytes X64InternEntrySteps X64DriverInternCall
  X64DriverRomNames X64RomNamesBytes X64RomNamesHead X64DriverRomBlock
  X64RomPairFrame X64CheckAOuter X64CheckAPresize
  X64InternNumericBytes X64InternNumericSteps X64DriverNumericPins
  AguaLStackFrames AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall
  AguaLCheckLoadedCapacity AguaLCheckLoadedPresize AguaLCheckLoadedIntern.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PresizeNumericFields.
Local Opaque checkerTable AguaCheckerInlinedProgram loaded
  nameContinuation internContinuation checkResult.

Lemma paired_after_return b d target base size ip pp sp input pins origin s :
  PinFits b -> AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  InternImage b (dmem d) -> InternPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  (forall q, CodeOutside base size sp q -> dmem origin q = dmem d q) ->
  U (regs origin RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  U (regs origin R14) = 4611686018427366523 ->
  PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) origin s ->
  InternPath b 4 (AtIntern b G (presized input pins) (machine s)) s.
Proof.
  intros Fits Call Size Bytes Placed G Frame Distance Fuel Post.
  destruct Post as [Mem Kept PC Zero SP Table FuelKept Vec Image].
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  pose proof (abi_stack_size checkerTable base ip (List.length input)
    pp (List.length pins)) as High.
  destruct (restored_bounds G origin (machine s) Layout High Distance SP) as [Bounds Room].
  destruct s as [t p]. cbn [pc] in PC. subst p.
  apply (paired_intern_call_steps b G (presized input pins) t Fits Layout Bounds Room Mem Table).
  - cbn [machine] in FuelKept. now rewrite FuelKept.
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (Placed i I)).
  - intros i v Cell.
    assert (I : (i < List.length (map B internCallBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    pose proof (Placed i I) as Outside.
    pose proof (placed_outside d target base size ip pp sp input pins _ Call Size Outside) as Off.
    cbn [machine] in Kept.
    exact (eq_trans (Kept _ (or_introl Off))
      (eq_trans (Frame _ Outside) (Bytes i v Cell))).
Qed.

Lemma paired_after_intern b d target base size ip pp sp input pins origin t u :
  InternEntryFits b -> AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  InternEntryImage b (dmem d) -> InternEntryPlacement b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  (forall q, CodeOutside base size sp q -> dmem origin q = dmem d q) ->
  U (regs origin RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  PresizeResult b G (AguaLCheckLoadedCapacity.loaded input pins) origin t ->
  AtIntern b G (presized input pins) (machine t) u ->
  (forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q) /\
  InternEntryPath b 13 (fun v => AtRomNames b G (presized input pins) v /\
    CallerKept (dmem (machine u)) v /\
    forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine v) q = dmem (machine u) q) u.
Proof.
  intros Fits Call Size Bytes Placed G Frame Distance Post Entry.
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size) as Layout.
  pose proof (result_sp _ _ _ _ _ Post) as SP.
  pose proof (intern_exact _ _ _ _ _ Entry) as Exact.
  pose proof (abi_stack_size checkerTable base ip (List.length input)
    pp (List.length pins)) as High.
  destruct (restored_bounds G origin (machine t) Layout High Distance SP) as [Bounds Room].
  assert (Keep : forall q, CodeOutside base size sp q -> dmem (machine u) q = dmem d q).
  { intros q Outside. rewrite Exact.
    pose proof (placed_outside d target base size ip pp sp input pins q Call Size Outside) as Off.
    exact (eq_trans (intern_state_outside b G (machine t) q Layout Bounds Room (proj1 Off))
      (eq_trans (result_frame _ _ _ _ _ Post q (or_introl Off)) (Frame q Outside))). }
  assert (Dist : U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741752).
  { rewrite Exact, intern_state_stack. unfold callSP. now rewrite SP, add_sub_restore. }
  assert (Image : InternEntryImage b (dmem (machine u))).
  { intros i x Cell.
    assert (I : (i < List.length (map B internEntryBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Keep _ (Placed i I)) (Bytes i x Cell)). }
  assert (Apart : InternEntryOffStack b G).
  { intros i I. exact (body_off_stack d target base size ip pp sp input pins _
      Call Size (Placed i I)). }
  split; [exact Keep|].
  exact (paired_first_names_call_frame b G (presized input pins) (machine t)
    u Fits Layout eq_refl Entry Dist (intern_vector_length input pins) Image Apart).
Qed.

Definition PresizeSource input pins a r n :=
  (forall fuel, AguaL.run AguaCheckerInlinedProgram fuel "presize_tables" [] (loaded input pins) =
    match fuel with
    | O => AguaL.Error AguaL.OutOfFuel
    | Datatypes.S _ => AguaL.Ok ([regs (machine r) RAX],presized input pins)
    end) /\
  (forall fuel, AguaL.run AguaCheckerInlinedProgram fuel "intern_reserved_pins" []
    (presized input pins) =
    match fuel with
    | O => AguaL.Error AguaL.OutOfFuel
    | Datatypes.S k => reservedResult input pins k
    end) /\
  (forall k, AguaL.run AguaCheckerInlinedProgram k "rom_names_to"
    [regs (machine n) RDI;regs (machine n) R8;regs (machine n) R9] (presized input pins) =
    firstTraversal input pins k) /\
  (forall k, checkResult input pins k =
    if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))
    then nameContinuation input pins a k else AguaL.Error AguaL.OutOfFuel).

Lemma presize_source b G input pins a origin r n :
  InternResult input pins a ->
  PresizeResult b G (loaded input pins) origin r ->
  AtRomNames b G (presized input pins) n ->
  PresizeSource input pins a r n.
Proof.
  intros Source Returned At. unfold PresizeSource.
  rewrite (result_zero _ _ _ _ _ Returned). split.
  - intros [|k]; [rewrite (@AguaLProgramRun.run_lookup _ _ _ _ [] _ presize_lookup);
      reflexivity|exact (run_loaded_presize input pins k)].
  - split.
    + intros [|k]; [rewrite (@AguaLProgramRun.run_lookup _ _ _ _ [] _ reserved_lookup);
        reflexivity|exact (run_reserved input pins k)].
    + split.
      * intro k. rewrite (names_rdi _ _ _ _ At), (names_r8 _ _ _ _ At), (names_r9 _ _ _ _ At).
        reflexivity.
      * intro k. rewrite (Source k), intern_continuation. reflexivity.
Qed.

Definition ReadyAtNames b d G base size sp input pins a p r i n :=
  PresizeResult b G (loaded input pins) (machine p) r /\
  AtIntern b G (presized input pins) (machine r) i /\
  AtRomNames b G (presized input pins) n /\
  CallerKept (dmem (machine i)) n /\
  Slots b G (machine n) /\
  RomNamesEntry b G (presized input pins) (W 0) (W 51) (W 1) (afterRomNamesCall b) n /\
  RomNamesOffStack b G /\
  (forall q, CodeOutside base size sp q -> dmem (machine n) q = dmem d q) /\
  PresizeSource input pins a r n.

Lemma names_ready b d target base size ip pp sp input pins extra a t p r i n :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutOk G ->
  ReadyAtPresize b d G base size sp input pins a t p ->
  PresizeResult b G (loaded input pins) (machine p) r ->
  AtIntern b G (presized input pins) (machine r) i ->
  AtRomNames b G (presized input pins) n ->
  CallerKept (dmem (machine i)) n ->
  (forall q, CodeOutside base size sp q -> dmem (machine n) q = dmem d q) ->
  ReadyAtNames b d G base size sp input pins a p r i n.
Proof.
  intros (Call & Size & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Image & Placed & _) G Layout [Entry [Old [_ [_ [_ [_ Source]]]]]] Post At Names Kept Keep.
  split; [exact Post|]. split; [exact At|]. split; [exact Names|]. split; [exact Kept|].
  split.
  - pose proof (abi_stack_size checkerTable base ip (List.length input)
      pp (List.length pins)) as High.
    destruct (X64CheckAPresize.after_presize _ _ _ _ _ Layout High
      (abi_headers base ip (List.length input) pp (List.length pins)) Old
      (pe_distance _ _ _ _ _ _ Entry) Post) as [AtCall CallSpace].
    pose proof (X64CheckAPresize.after_intern _ _ _ _ _ Layout High AtCall CallSpace At) as Pushed.
    refine (X64CheckAOuter.bytes b G (machine i) (machine n) Layout High Pushed _).
    intros q _ Above. apply Kept. pose proof (names_distance _ _ _ _ Names). lia.
  - split.
    + apply first_rom_names_entry; [exact Names|].
      intros j x Cell.
      assert (I : (j < List.length (map B romNamesBytes))%nat).
      { apply nth_error_Some. rewrite Cell. discriminate. }
      exact (eq_trans (Keep _ (Placed j I)) (Image j x Cell)).
    + split.
      * intros j J. exact (body_off_stack d target base size ip pp sp input pins _
          Call Size (Placed j J)).
      * exact (conj Keep (presize_source b G input pins a (machine p) r n Source Post Names)).
Qed.
End X64PresizeNumericFields.
