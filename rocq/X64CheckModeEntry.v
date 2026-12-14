(** Preserve code from the original caller image through the internal CALL.
    Execute the stack guard and actual mode tests, then hand the generated
    one-argument check_a its zero argument on the same saved frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupGuardAbi X64SetupStoreBytes X64SetupStoreSequence
  X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage X64CheckerSetup
  X64CheckerEntry X64CheckerTrampoline X64CheckerEntryFrame X64EnterPrologueBytes
  X64CheckerCallBytes X64CheckerCallInput X64CheckerCodeFrame
  AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiCallerLayout AguaLAbiGlobalCell AguaLAbiInitialHeap AguaLAbiModeSetup
  AguaLTrampolineInput AguaLTrampolineSetupInput AguaLTrampolineEntering
  AguaCheckerTable AguaCheckerAbi AguaCheckerInlinedPart005.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupGuardAbi X64SetupStoreBytes X64SetupStoreSequence
  X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage X64CheckerSetup
  X64CheckerEntry X64CheckerTrampoline X64CheckerEntryFrame X64EnterPrologueBytes
  X64CheckerCallBytes X64CheckerCallInput X64CheckerCodeFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiCallerLayout AguaLAbiGlobalCell AguaLAbiInitialHeap AguaLAbiModeSetup
  AguaLTrampolineInput AguaLTrampolineSetupInput AguaLTrampolineEntering.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLCheckModeThree.
Import AguaLCheckModeThree.
From ConLeche Require Import X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeInput X64CheckModeRun AguaLCompileContext AguaLWFCalleeEntry
  AguaLTrampolineCaller AguaLPhysicalFrame AguaLStatementPost.
Import X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame X64CheckModeInput
  X64CheckModeRun AguaLCompileContext AguaLWFCalleeEntry AguaLTrampolineCaller
  AguaLPhysicalFrame AguaLStatementPost.
Open Scope Z_scope.
Open Scope list_scope.
Module X64CheckModeEntry.

Definition ModeCodeOutside b base size sp :=
  (forall i, (i < 31)%nat -> CodeOutside base size sp (offset (checkPC b) i)) /\
  (forall i, (i < 33)%nat -> CodeOutside base size sp (offset (checkModePC b 56) i)).

Lemma mode_image_preserved b base size sp m m' :
  CheckModeImage b m -> ModeCodeOutside b base size sp ->
  (forall q, CodeOutside base size sp q -> m' q = m q) ->
  CheckModeImage b m'.
Proof.
  intros [First Second] [Left Right] Frame. split.
  - intros i v At. rewrite Frame; [exact (First i v At)|].
    apply Left. change (i < List.length (map B checkHeadBytes))%nat.
    apply nth_error_Some. rewrite At. discriminate.
  - intros i v At. rewrite Frame; [exact (Second i v At)|].
    apply Right. change (i < List.length (map B checkThreeBytes))%nat.
    apply nth_error_Some. rewrite At. discriminate.
Qed.

Lemma check_a_arity : AguaL.nparams AguaCheckerInlinedFn0174 = 1%nat.
Proof. reflexivity. Qed.
Local Opaque Nat.pow abiSlot abiNeed abiStack checkerTable initialHeap
  AguaCheckerInlinedFn0173 AguaCheckerInlinedFn0174 checkerGroups sequenceBytes
  guardRun tailRun prologueRun callRun.

Lemma check_a_incoming d : regs d RDI = W 0 -> IncomingABI AguaCheckerInlinedFn0174 [W 0] d.
Proof.
  intro Zero. constructor.
  - rewrite check_a_arity. cbn [firstn argRegs List.length Nat.leb].
    intros [|[|j]] r At; cbn in At; try discriminate.
    inversion At; subst r. exact Zero.
  - rewrite check_a_arity. cbn [argRegs List.length]. lia.
Qed.

Record AtCheckA b G sp ready m d (s : state) : Prop := {
  branch_execution : Mode3Result b d (address (stackLow G)) s;
  branch_address : U (pc s) = b + 1844407;
  branch_abi : IncomingABI AguaCheckerInlinedFn0174 [W 0] (machine s);
  branch_source : SelectCheckA m (regs (machine s) RDI);
  branch_memory : MemRel G m (dmem (machine s));
  branch_saved : CallerSaved G sp ready (imagePC b 55) (machine s);
  branch_bounds : FrameBounds G (machine s) 0;
  branch_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  branch_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (afterCall b));
  branch_distance : U (regs (machine s) RAX) = 1073741816;
  branch_fuel : U (regs (machine s) R14) = 4611686018427387900
}.

Lemma check_a_results b G sp ready m before final s :
  CheckModeFits b -> AguaL.globals m 8 = W 3 ->
  Dispatched b G sp ready m before final ->
  U (sub (regs (machine final) RSP) (address (stackLow G))) = 1073741816 ->
  Mode3Result b (machine final) (address (stackLow G)) s ->
  AtCheckA b G sp ready m (machine final) s.
Proof.
  intros Fits Mode [[PC State Memory Bounds Incoming Saved Table Fuel Ret Stack Vectors] _]
    Space Run. constructor; [exact Run|..].
  all: destruct Run as [Target Actual Zero Dist SP Remaining Mem Vector Other].
  - rewrite Target. exact (checkAPC_unsigned b Fits).
  - apply check_a_incoming. exact Zero.
  - rewrite Zero. exact (generated_check_mode_three m Mode).
  - rewrite Mem. exact Memory.
  - eapply caller_saved_frame; [exact Mem|apply Other;discriminate|exact Saved].
  - unfold FrameBounds,frameTop. rewrite SP. exact Bounds.
  - rewrite (Other R15) by discriminate. exact Table.
  - rewrite Mem, SP. exact Ret.
  - rewrite Dist. exact Space.
  - rewrite Remaining, Fuel. reflexivity.
Qed.

Lemma mode_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> checkModeRun b n P s -> checkModeRun b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [checkModeRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

Lemma check_mode_continue b d target base size ip pp sp input pins ready before final :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  CheckModeFits b -> CheckModeImage b (dmem d) -> ModeCodeOutside b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  before = setupInput G 0 ready ->
  Entered G AguaCheckerInlinedFn0173 [] sp ready (imagePC b 55) m before ->
  Dispatched b G sp ready m before final ->
  checkModeRun b 14 (AtCheckA b G sp ready m (machine final)) final.
Proof.
  intros Call Size Mode Fits Loaded Outside G m Before Entry Dispatch.
  destruct (dispatched_mode_inputs b sp ready before final base ip pp input pins Dispatch)
    as [Input [Space Fuel]].
  assert (Image : CheckModeImage b (dmem (machine final))).
  { eapply mode_image_preserved; [exact Loaded|exact Outside|].
    intros q Apart. exact (dispatch_code_frame b d target base size ip pp sp input pins
      ready AguaCheckerInlinedFn0173 m before final q Call Size Mode Before Entry
      (proj1 Dispatch) Apart). }
  eapply mode_post with (P:=Mode3Result b (machine final) (address (stackLow G))).
  - intros s Result. exact (check_a_results b G sp ready m before final s Fits eq_refl Dispatch Space Result).
  - destruct final as [current here].
    assert (At : here = checkPC b) by exact (check_pc _ _ _ _ _ _ _ _ _ (proj1 Dispatch)).
    subst here. eapply check_mode_three; [exact Image|exact Input].
Qed.

Lemma total_steps : (24 + (10901 + 3) + 12 + 3 + 14 = 10957)%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem checker_driver_to_check_a b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  CheckModeFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) ->
  BytesAt (dmem d) (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes) ->
  CodePlacement b base size sp checkerGroups tailBytes ->
  BytesAt (dmem d) (enterPC b) dispatchBytes ->
  DispatchPlacement b base size sp ->
  CheckModeImage b (dmem d) -> ModeCodeOutside b base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  guardRun b 24
    (fun stores => tailRun b (10901 + 3)%nat
      (fun entry =>
        pc entry = enterPC b /\
        ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
          (called b d target) (machine entry) /\
        prologueRun 12
          (fun before =>
            pc before = burnPC b /\
            machine before = setupInput G 0 (machine entry) /\
            Entered G AguaCheckerInlinedFn0173 [] sp (machine entry)
              (imagePC b 55) m (machine before) /\
            callRun b 3 (fun final =>
              Dispatched b G sp (machine entry) m (machine before) final /\
              checkModeRun b 14 (AtCheckA b G sp (machine entry) m (machine final)) final) before)
          entry) stores)
    (State d (imagePC b 0)).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Apart Image Outside.
  cbn zeta.
  assert (Enough : DispatchFits b).
  { destruct Fits. unfold DispatchFits. lia. }
  pose proof (checker_driver_to_check b d target base size ip pp sp input pins Call Size
    Input Pins Enough Code Mode Guard Stores Placement Loaded Apart) as Run.
  eapply guard_post; [|exact Run]. intros stores Tail.
  eapply tail_post; [|exact Tail]. intros entry [At [Ready Enter]].
  split; [exact At|]. split; [exact Ready|].
  eapply prologue_post; [|exact Enter]. intros before [PC [Setup [Entry Invoke]]].
  split; [exact PC|]. split; [exact Setup|]. split; [exact Entry|].
  eapply call_post; [|exact Invoke]. intros final Dispatch. split; [exact Dispatch|].
  exact (check_mode_continue b d target base size ip pp sp input pins (machine entry)
    (machine before) final Call Size Ready Fits Image Outside Setup Entry Dispatch).
Qed.
End X64CheckModeEntry.
Print Assumptions X64CheckModeEntry.checker_driver_to_check_a.
