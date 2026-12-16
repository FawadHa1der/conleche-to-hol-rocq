(** Use the stack and live argument registers computed by the caller.
    Transfer memory invariants only. The actual call uses the exact
    register map produced by the nine steps. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64CallHoare
  X64ExecutionBound X64NumericExecution X64ELFMapping X64ELFMainCall X64OutputFrame
  X64OutputSteps X64CallerArguments X64CallerBytes X64CallerSelect X64CallerExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall AguaLAbiCall
  AguaLELFMainCall AguaLELFTailImage AguaLELFCallerStack.
Import X64Words X64 X64Memory X64SetupStoreBytes X64CallHoare
  X64ExecutionBound X64NumericExecution X64ELFMapping X64ELFMainCall X64OutputFrame
  X64OutputSteps X64CallerArguments X64CallerBytes X64CallerSelect X64CallerExecution
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall AguaLAbiCall
  AguaLELFMainCall AguaLELFTailImage AguaLELFCallerStack.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFCallerReady.

Lemma transfer_call b base size ip sp input pins target old new :
  0 <= b -> Z.of_nat (List.length pins) = 1441908 ->
  AbiCall base size ip (pinPointer b) sp input pins target old ->
  dmem new = dmem old -> regs new RSP = regs old RSP ->
  regs new R8 = address base -> regs new R9 = address size ->
  regs new RDI = address ip -> regs new RSI = address (List.length input) ->
  regs new RDX = site b 12400 -> regs new RCX = W 1441908 ->
  AbiCall base size ip (pinPointer b) sp input pins target new.
Proof.
  intros Low Size Call Memory Stack Region Length Input Count Pins PinSize.
  destruct Call as [OldRegs _ SP ReadInput ReadPins Zero RegionFit InputFit PinFit
    InputRegion PinRegion Buffers Return Caller Room Fit].
  constructor.
  - constructor; [exact Region|exact Input|exact Count| |].
    + unfold address. rewrite (pin_address b Low). exact Pins.
    + unfold address. rewrite Size. exact PinSize.
  - exact Length.
  - exact (eq_trans Stack SP).
  - rewrite Memory. exact ReadInput.
  - rewrite Memory. exact ReadPins.
  - rewrite Memory. exact Zero.
  - exact RegionFit.
  - exact InputFit.
  - exact PinFit.
  - exact InputRegion.
  - exact PinRegion.
  - exact Buffers.
  - rewrite Memory. exact Return.
  - rewrite Memory. exact Caller.
  - exact Room.
  - exact Fit.
Qed.

Definition mainEntry f b value base size ip sp input mode rs d :=
  beforeSerial b (caller f b value base size ip sp input mode rs d)
    mode (address base) (address size).
Definition callerPrior f b value base size ip sp input mode rs d :=
  prior f b value base size ip sp input (withFrame base size sp mode rs d).

Lemma same_slot f b value base size ip sp input mode rs d :
  let next := mainEntry f b value base size ip sp input mode rs d in
  let original := callerPrior f b value base size ip sp input mode rs d in
  callSP next = callSP original.
Proof.
  intros next original.
  change (sub (localSP sp) (W 8) = sub (add (address sp) (W 8)) (W 8)).
  now rewrite caller_stack.
Qed.

Lemma same_stack f b value base size ip sp input mode rs d :
  let next := mainEntry f b value base size ip sp input mode rs d in
  let original := callerPrior f b value base size ip sp input mode rs d in
  dmem (callState next (returnPC b)) = dmem (callState original (returnPC b)).
Proof.
  intros next original.
  pose proof (same_slot f b value base size ip sp input mode rs d) as SP.
  unfold callState. unfold next,original. rewrite SP. reflexivity.
Qed.

Theorem caller_ready f text pins b value base size ip sp input mode rs d :
  MainFile f text pins -> 0 <= b -> 2642696+b <= Z.of_nat base -> (base+size <= ip)%nat ->
  (ip + List.length input + 24 <= sp)%nat -> Z.of_nat (sp+384)<wordModulus ->
  FileAt f 1494775 selectText -> FileAt f 1494933 serialText ->
  jobs mode < 2 ->
  let start := caller f b value base size ip sp input mode rs d in
  let next := mainEntry f b value base size ip sp input mode rs d in
  (forall bits, drive callerExecute 9 (State start (site b 1498871)) bits =
    Some (State next (callPC b),bits)) /\
  AguaLELFMainCall.Ready b base size ip sp input pins text next.
Proof.
  intros FileOK Low Image Region Input Top Select Serial Few start next.
  pose proof (AguaLELFMainCall.binary _ _ _ FileOK) as Binary.
  destruct (caller_facts f text b value base size ip sp input mode rs d
    Binary Low Image Region Input Top) as (Loaded & Mode & Base & Size & SlotOK).
  pose proof (select_loaded _ _ _ Loaded Select) as Begin.
  pose proof (serial_loaded _ _ _ Loaded Serial) as EndAt.
  split.
  - intro bits. exact (proj1 (to_serial b start mode (address base) (address size)
      bits Begin EndAt Mode Base Size Few)).
  - destruct (AguaLELFMainCall.prepare f text pins b value base size ip sp input
      (withFrame base size sp mode rs d) FileOK Low Image Region Input ltac:(lia))
      as [_ Text Apart Call].
    pose proof (same_stack f b value base size ip sp input mode rs d) as Memory.
    constructor.
    + intro bits. apply call_step; [|exact SlotOK].
      exact (embedded_call f text b value (putBuffer ip input
        (blank base size sp (dmem (withFrame base size sp mode rs d))))
        Binary (default_call _ _ _ FileOK) Low ltac:(lia)).
    + unfold next. rewrite Memory. exact Text.
    + exact Apart.
    + refine (transfer_call b base size ip sp input pins (returnPC b) _ _ Low
        (pin_size _ _ _ FileOK) Call Memory _ _ _ _ _ _ _).
      * rewrite !X64CallHoare.call_stack. exact (same_slot f b value base size ip sp input mode rs d).
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
Qed.

Theorem phase_a_entry f text b value base size ip sp input mode rs d :
  CheckerFile f text -> 0 <= b -> 2642696+b <= Z.of_nat base -> (base+size <= ip)%nat ->
  (ip + List.length input + 24 <= sp)%nat -> Z.of_nat (sp+384)<wordModulus ->
  FileAt f 1494775 selectText -> FileAt f 1494802 phaseAText ->
  2 <= jobs mode ->
  let start := caller f b value base size ip sp input mode rs d in
  let next := beforePhaseA b start mode (address base) (address size) in
  let entry := callState next (site b 1498924) in
  forall bits,
    drive callerExecute 12 (State start (site b 1498871)) bits =
      Some (State entry (site b 1500476),bits) /\
    CallerArgs b start mode (address base) (address size) next /\
    regs entry R12 = address base /\ regs entry RBX = address size /\
    load 8 (dmem entry) (regs entry RSP) = Some (U (site b 1498924)).
Proof.
  intros Binary Low Image Region Input Top Select Parallel Many start next entry bits.
  destruct (caller_facts f text b value base size ip sp input mode rs d
    Binary Low Image Region Input Top) as (Loaded & Mode & Base & Size & SlotOK).
  exact (to_phase_a b start mode (address base) (address size) bits
    (select_loaded _ _ _ Loaded Select) (phase_a_loaded _ _ _ Loaded Parallel)
    Mode Base Size Many SlotOK).
Qed.

End AguaLELFCallerReady.
Print Assumptions AguaLELFCallerReady.caller_ready AguaLELFCallerReady.phase_a_entry.
