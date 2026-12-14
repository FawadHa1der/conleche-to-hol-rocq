(** From the external ca_start call to the first instruction of ca_f_check.
    The four consecutive runs use the previously defined current-memory
    decoders. The setup tail, trampoline and CALL all start in the actual
    predecessor state. The endpoint is before any checker-body fetch.
    The generated zero-argument declaration is the function named by
    AguaCheckerEntry.checker_entry_lookup. No body semantics are assumed. *)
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
Module X64CheckerDispatch.

Lemma dispatch_arity : AguaL.nparams AguaCheckerInlinedFn0173 = O.
Proof. reflexivity. Qed.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups
  AguaCheckerInlinedFn0173 sequenceBytes.

(** The furthest PC is the CALL target. The 62 newly loaded bytes must
    survive writes in the allocation and the 32-byte caller stack window. *)
Definition DispatchFits b := 0 <= b /\ b + 1844268 < wordModulus.
Definition dispatchBytes := map B prologueBytes ++ checkerCallBytes.
Definition DispatchPlacement b base size sp :=
  forall i x, (i < 62)%nat ->
    (base <= x < base + size \/ sp - 24 <= x < sp + 8)%nat ->
    prologuePC b i <> address x.

Lemma dispatch_addresses b : DispatchFits b ->
  U (checkPC b) = b + 1844268 /\ U (afterCall b) = b + 1763536.
Proof.
  intros [Lo Hi]. split.
  - unfold checkPC. rewrite U_W. apply Z.mod_small. lia.
  - assert (At : afterCall b = W (b + 1763525 + Z.of_nat 11)).
    { unfold afterCall, offset, burnPC. now rewrite U_W, W_add_mod. }
    rewrite At, U_W.
    change ((b + 1763525 + 11) mod wordModulus = b + 1763536).
    rewrite Z.mod_small by lia. lia.
Qed.

Lemma dispatch_frames b d target base size ip pp sp input pins ready :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  TrampolineInput (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    [] sp (imagePC b 55) ready ->
  BytesAt (dmem d) (enterPC b) dispatchBytes -> DispatchPlacement b base size sp ->
  EnterImage b (dmem ready) /\
  ProloguePlacement b
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) sp /\
  BytesAt (dmem (setupInput
      (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) 0 ready))
    (burnPC b) checkerCallBytes.
Proof.
  intros Call Size Mode Input Loaded Place.
  assert (Image : BytesAt (dmem ready) (enterPC b) dispatchBytes).
  { eapply (caller_bytes b d target base size ip pp sp input pins ready _ _
      Call Size Mode Loaded).
    intros i I x X. apply (Place i x); [exact I|].
    destruct X as [Inside|Return]; [left; exact Inside|right; lia]. }
  unfold dispatchBytes in Image.
  destruct (bytes_split _ _ _ _ Image) as [Prefix Burn].
  change (BytesAt (dmem ready) (prologuePC b 51) checkerCallBytes) in Burn.
  rewrite burn_address in Burn.
  assert (Small : (abiNeed checkerTable <= size)%nat).
  { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
    unfold drvNeed in Size. lia. }
  pose proof (abi_call_geometry checkerTable base size ip pp sp input pins
    target d Call Small) as Geometry.
  assert (Safe : forall i, (i < 62)%nat ->
    ClearOfSaves (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
      sp (prologuePC b i)).
  { intros i I x X. apply (Place i x I). destruct X as [Table|Stack].
    - left. exact (abi_save_inside checkerTable base size ip (List.length input)
        pp (List.length pins) x checker_abi_table_valid Geometry Table).
    - right. lia. }
  split; [exact Prefix|]. split.
  - intros i x I X. exact (Safe i ltac:(lia) x X).
  - eapply call_image_after_stack; [exact Input|exact Burn|].
    intros i I. rewrite <- burn_address. unfold prologuePC. rewrite offset_add.
    exact (Safe (51 + i)%nat ltac:(lia)).
Qed.

Lemma prologue_post n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> prologueRun n P s -> prologueRun n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [prologueRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.
Lemma call_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> callRun b n P s -> callRun b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [callRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

Local Opaque guardRun tailRun prologueRun callRun.

(** Preserve the two distinct return addresses. The trampoline returns
    to image offset 55. The callee's new stack word points to the jump at
    ca_enter+62. CheckerCallResult also specifies the representational
    memory relation, frame bounds, incoming ABI, saved caller state,
    decremented fuel, table pointer, stack pointer and vector registers. *)
Definition Dispatched b G sp ready m before final :=
  CheckerCallResult b G AguaCheckerInlinedFn0173 sp ready (imagePC b 55)
    m before final /\
  U (pc final) = b + 1844268 /\ U (afterCall b) = b + 1763536.

Lemma dispatch_after_setup b d target base size ip pp sp input pins ready :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  DispatchFits b -> BytesAt (dmem d) (enterPC b) dispatchBytes ->
  DispatchPlacement b base size sp ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  let m := AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3) in
  prologueRun 12
    (fun before =>
      pc before = burnPC b /\
      machine before = setupInput G 0 ready /\
      Entered G AguaCheckerInlinedFn0173 [] sp ready (imagePC b 55) m (machine before) /\
      callRun b 3 (Dispatched b G sp ready m (machine before)) before)
    (State ready (enterPC b)).
Proof.
  intros Call Size Fits Loaded Place Mode. cbn zeta.
  destruct (checker_enter_represents b d target base size ip pp sp input pins ready
    Call Size Mode) as [Input Memory].
  destruct (dispatch_frames b d target base size ip pp sp input pins ready
    Call Size Mode Input Loaded Place) as [Image [Safe Burn]].
  pose proof (checker_trampoline_layout d target base size ip pp sp input pins Call Size)
    as Layout.
  assert (Prologue : PrologueFits b).
  { destruct Fits as [Lo Hi]. unfold PrologueFits. lia. }
  pose proof (actual_enter_prologue b _ AguaCheckerInlinedFn0173 sp (imagePC b 55)
    ready _ Prologue Image Safe Layout
    (checker_trampoline_args base ip (List.length input) pp (List.length pins))
    dispatch_arity Input Memory) as Enter.
  eapply prologue_post; [|exact Enter].
  intros [before here] [At [_ [Exact [_ Entry]]]].
  cbn [pc machine] in At, Exact, Entry. rewrite burn_address in At. subst here.
  split; [reflexivity|]. split; [exact Exact|]. split; [exact Entry|].
  rewrite <- Exact in Burn.
  pose proof (actual_checker_call_entered b checkerTable (abiGlobalOffset checkerTable 8)
    (W 3) (called b d target) _ AguaCheckerInlinedFn0173 sp ready (imagePC b 55)
    _ before Burn Layout
    (abi_stack_call_room checkerTable base ip (List.length input) pp (List.length pins))
    dispatch_arity Input Mode Entry) as Invoke.
  eapply call_post; [|exact Invoke].
  intros final Result. split; [exact Result|].
  destruct Result as [PC _ _ _ _ _ _ _ _ _ _]. rewrite PC. exact (dispatch_addresses b Fits).
Qed.

(** Execution counts use the same units as the individual byte runners.
    The 10,901 store instructions encode 5,361 setup values. *)
Lemma dispatch_count : (24 + (10901 + 3) + 12 + 3 = 10943)%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem checker_driver_to_check b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  DispatchFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) ->
  BytesAt (dmem d) (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes) ->
  CodePlacement b base size sp checkerGroups tailBytes ->
  BytesAt (dmem d) (enterPC b) dispatchBytes ->
  DispatchPlacement b base size sp ->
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
            callRun b 3 (Dispatched b G sp (machine entry) m (machine before)) before)
          entry) stores)
    (State d (imagePC b 0)).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Apart. cbn zeta.
  assert (Setup : GuardFits b).
  { destruct Fits as [Lo Hi]. unfold GuardFits. lia. }
  pose proof (checker_driver_to_enter b d target base size ip pp sp input pins
    Call Size Input Pins Setup Code Mode Guard Stores Placement) as Run.
  eapply guard_post; [|exact Run]. intros stores Tail.
  eapply tail_post; [|exact Tail]. intros [ready here] [At [Ready _]].
  cbn [pc machine] in At, Ready. subst here. split; [reflexivity|]. split; [exact Ready|].
  exact (dispatch_after_setup b d target base size ip pp sp input pins ready
    Call Size Fits Loaded Apart Ready).
Qed.
End X64CheckerDispatch.
Print Assumptions X64CheckerDispatch.checker_driver_to_check.
