(** Connect the sequential driver to the original source's prepared
    declarations. A successful first run marked for phase B reaches
    preparation even if phase B later fails. An early phase A error
    carries no such claim. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend SourcePreludeParse SourcePreparation
  SourceHoistDecodedIndex X64Words X64 X64ExecutionBound X64NumericExecution
  X64ELFCall X64ELFContent AguaL AguaLModeDispatch AguaLStatementContract
  AguaLAbiCall AguaLAbiLayout AguaLAbiInitialHeap AguaLArenaMemory
  AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
  AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord AguaLRomNamesPins
  AguaCheckerReservedNameValues AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerModeCode AguaCheckerModeSource AguaCheckerCallExecution
  AguaCheckerCompleteDriverExecution AguaCheckerDriverAcceptance AguaCheckerInitialStages
  AguaCheckerEntryAfterFrontend AguaCheckerEntryPreparedAcceptedPins AguaLDriverPhases
  AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult AguaLELFChecker.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution X64ELFCall
  X64ELFContent AguaL AguaLModeDispatch AguaLStatementContract AguaLAbiCall
  AguaLAbiLayout AguaLAbiInitialHeap AguaLArenaMemory AguaLFrontTenSourceState
  AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInputList
  AguaLFrontAllFileInput AguaLFrontAllFileRecord AguaLRomNamesPins SourceHoistDecodedIndex
  AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult AguaLELFChecker.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverPreparedPins.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerAfterPreparation
  SourcePreludeParse.state abiFuel abiFuelM.

(** Keep the same return values and final heap as the driver's first
    call, including the residual program from intern_all_pins onwards. *)
Definition PreparedFirst input pins values final :=
  checkerDriverFirst input pins = Ok (values,final) /\
  CheckerInitialStageFacts input pins final /\
  exists returned,
    values = [hd (W 0) returned] /\ returned <> [W 1] /\
    run AguaCheckerSourceProgram abiFuelM "check_a" [W 0]
      (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3)) = Ok (returned,final) /\
    exists records k signal last prepared names levels lists graph persistent scratch
        handles nameHandles levelHandles raw user declarations,
    AllFileInputLines (frontInput (initialHeap checkerTable input pins)) 0 records /\
    abiFuelM = Datatypes.S k /\ returned = retVal signal /\ final = heap last /\
    applyAllFileLines StateD_init records = inr user /\
    Related declarations (SourcePreparation.prepare
      (st_decls SourcePreludeParse.state) (st_decls user)) /\
    TenSourceState names levels lists graph persistent scratch (heap prepared)
      handles nameHandles levelHandles raw /\
    ParamReady (heap prepared) /\ FullDeclarationArena levels (heap prepared) declarations /\
    readWord (heap prepared) (tier0 1) (W 1) = W 0 /\
    NamesPinned (heap prepared) (W 1) checkerReservedPrimaryNames /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation (setLocs prepared [2%nat] [W 0]) = Ok (signal,last).

Local Opaque checkerDriverFirst checkerDriverSecond.
Local Lemma selected_first result values final :
  mapResult firstResult result = Ok (values,final) ->
  exists vs, values = [hd (W 0) vs] /\ result = Ok (vs,final).
Proof.
  destruct result as [[vs m]|e]; cbn [mapResult AguaL.bind firstResult]; [|discriminate].
  intro Run. inversion Run. subst values final. exists vs. split; reflexivity.
Qed.

Theorem driver_first_prepared input pins values final :
  Z.of_nat (List.length input) < halfModulus ->
  checkerDriverFirst input pins = Ok (values,final) ->
  hd (W 0) values <> W 1 ->
  PreparedFirst input pins values final.
Proof.
  intros Small Run Active.
  assert (Room : Z.of_nat (List.length input) + 4 < wordModulus).
  { unfold halfModulus in Small. unfold wordModulus. lia. }
  split; [exact Run|]. split; [exact (checker_driver_first_initial _ _ _ _ Run)|].
  rewrite AguaLDriverPhases.first_dispatch in Run.
  destruct (selected_first _ _ _ Run) as [vs [Values PhaseA]].
  assert (Continue : vs <> [W 1]).
  { intro One. apply Active. rewrite Values, One. reflexivity. }
  exists vs. split; [exact Values|]. split; [exact Continue|]. split; [exact PhaseA|].
  exact (checker_entry_prepared_accepted_pins input pins checkerMode (W 3) abiFuelM
    [W 0] vs final Continue Room PhaseA).
Qed.

Local Lemma marked_not_one w : halfModulus <= U w -> w <> W 1.
Proof.
  intros Marked Eq. rewrite Eq, U_W, Z.mod_small in Marked by (unfold wordModulus; lia).
  unfold halfModulus in Marked. lia.
Qed.
Local Lemma accept_not_one : checkerAccept <> W 1.
Proof. intro Eq. apply (f_equal U) in Eq. vm_compute in Eq. discriminate. Qed.

Definition PreparedAcceptance input pins :=
  exists vs m, PreparedFirst input pins vs m /\
    (hd (W 0) vs = checkerAccept \/
      (halfModulus <= U (hd (W 0) vs) /\
       exists ws u, checkerDriverSecond (sub (hd (W 0) vs) (W halfModulus)) m = Ok (ws,u) /\
         hd (W 0) ws = checkerAccept)).

Theorem drv_accepts_prepared input pins :
  DrvAccepts input pins -> PreparedAcceptance input pins.
Proof.
  intros [Small [_ (vs & m & First & Choice)]].
  exists vs,m. split; [|exact Choice].
  apply driver_first_prepared; [exact Small|exact First|].
  destruct Choice as [Direct|[Marked _]].
  - rewrite Direct. exact accept_not_one.
  - exact (marked_not_one _ Marked).
Qed.

Definition PreparedError input pins code :=
  (exists e, checkerDriverFirst input pins = Error e /\ errorCode e = code) \/
  (exists vs m, PreparedFirst input pins vs m /\ halfModulus <= U (hd (W 0) vs) /\
    exists e, checkerDriverSecond (sub (hd (W 0) vs) (W halfModulus)) m = Error e /\
      errorCode e = code).

Theorem drv_error_prepared input pins code :
  DrvErr input pins code -> PreparedError input pins code.
Proof.
  intros [Small [_ [Early|(vs & m & First & Marked & Later)]]]; [now left|].
  right. exists vs,m. split; [|exact (conj Marked Later)].
  exact (driver_first_prepared _ _ _ _ Small First (marked_not_one _ Marked)).
Qed.

Definition PreparedObservation input pins d :=
  (regs d RDX = W 0 -> regs d RAX = checkerAccept -> PreparedAcceptance input pins) /\
  (regs d RDX = W 2 -> PreparedError input pins (regs d RAX)).

Theorem driver_prepared initial target input pins s :
  DriverOutcome initial target input pins s -> PreparedObservation input pins (machine s).
Proof.
  intros [_ [_ [Accepted Failed]]]. split.
  - intros Status Word. exact (drv_accepts_prepared _ _ (Accepted Status Word)).
  - intro Status. exact (drv_error_prepared _ _ _ (Failed Status)).
Qed.

Corollary elf_driver_prepared other bias value base size ip pp sp input pins target d :
  0 <= bias -> 2642696 + bias < wordModulus ->
  separated bias base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target d ->
  let initial := mapped (checkerFileBytes other checkerText) bias value d in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (X64.State initial (W (1675062 + bias))) bits = Some (final,rest) /\
    CheckerReturn bias base size ip pp sp input pins initial target final /\
    DriverOutcome initial target input pins final /\
    PreparedObservation input pins (machine final).
Proof.
  intros Low High Apart Call.
  destruct (elf_driver_outcome _ bias value base size ip pp sp input pins target d
    (checker_slices other checkerText checker_extent) Low High Apart Call) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Outcome).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|].
  exact (driver_prepared _ _ _ _ _ Outcome).
Qed.

End AguaLDriverPreparedPins.
Print Assumptions AguaLDriverPreparedPins.driver_first_prepared.
Print Assumptions AguaLDriverPreparedPins.drv_accepts_prepared.
Print Assumptions AguaLDriverPreparedPins.drv_error_prepared.
Print Assumptions AguaLDriverPreparedPins.elf_driver_prepared.
