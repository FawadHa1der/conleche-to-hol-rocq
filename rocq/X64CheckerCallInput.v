(** Supply the real ca_f_check CALL from the established trampoline entry.
    Ownership comes from represented language-stack memory; fuel comes
    from the ABI setup value. The postcondition describes the callee's
    actual pushed frame, not an unchanged pre-CALL Entered record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CallHoare X64SetupStoreBytes
  X64CheckerCallBytes AguaL AguaLCompileContext AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLWFCalleeEntry AguaLEntryCallPush AguaLTrampolineInput AguaLTrampolineEntering
  AguaLTrampolineCaller AguaLTrampolineBurn AguaLAbiLayout AguaLAbiBinaryCode
  AguaLAbiModeSetup.
Import ListNotations X64Words X64 X64CallHoare X64SetupStoreBytes
  X64CheckerCallBytes AguaLCompileContext AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalCallPush
  AguaLWFCalleeEntry AguaLEntryCallPush AguaLTrampolineInput AguaLTrampolineEntering
  AguaLTrampolineCaller AguaLTrampolineBurn AguaLAbiLayout AguaLAbiBinaryCode
  AguaLAbiModeSetup.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckerCallInput.
Local Opaque Nat.pow abiSlot abiStack abiNeed abiFuelM.

Lemma abi_stack_call_room t base ip ni pp np :
  (stackLow (abiLayout t base ip ni pp np) + 8 <=
    stackHigh (abiLayout t base ip ni pp np))%nat.
Proof.
  assert (Room : (8 <= abiStack)%nat).
  { apply Nat2Z.inj_le. rewrite abi_stack_value. lia. }
  change (base + abiSlot + 8 <= base + abiSlot + abiStack)%nat. lia.
Qed.

Lemma entered_call_owned G fd vs sp original target m d :
  LayoutOk G -> (stackLow G + 8 <= stackHigh G)%nat ->
  Entered G fd vs sp original target m d ->
  exists old, load 8 (dmem d) (callSP d) = Some old.
Proof.
  intros Layout Room Entry.
  eapply entry_call_owned; [exact (entered_memory Entry)| |exact Room].
  exact (@entered_stack_value G fd vs sp original target m d Layout Entry).
Qed.

Lemma mode_entered_fuel t off value initial G fd vs sp original target m d :
  ModeSetupEntered t off value initial original ->
  Entered G fd vs sp original target m d ->
  U (regs d R14) = 4611686018427387902.
Proof.
  intros Mode Entry.
  rewrite (entered_fuel Entry), (mode_setup_fuel _ _ _ _ _ Mode), U_W, abi_fuel_binary.
  reflexivity.
Qed.

Lemma zero_arity_incoming fd d : AguaL.nparams fd = O -> IncomingABI fd [] d.
Proof.
  intro Arity. constructor.
  - rewrite Arity. cbn [firstn Nat.leb]. intros j r At. destruct j; discriminate.
  - rewrite Arity. intros Impossible. lia.
Qed.

Record CheckerCallResult b G fd sp original target m before (s : state) : Prop := {
  check_pc : pc s = checkPC b;
  check_state : machine s = callState (burned before) (afterCall b);
  check_memory : MemRel G m (dmem (machine s));
  check_bounds : FrameBounds G (machine s) 0;
  check_incoming : IncomingABI fd [] (machine s);
  check_saved : CallerSaved G sp original target (machine s);
  check_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  check_fuel : U (regs (machine s) R14) = 4611686018427387901;
  check_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (afterCall b));
  check_stack : U (regs (machine s) RSP) = Z.of_nat (stackHigh G) - 8;
  check_vectors : zmms (machine s) = zmms before
}.

Lemma checker_call_fields b t off value initial G fd sp original target m d :
  LayoutOk G -> (stackLow G + 8 <= stackHigh G)%nat -> AguaL.nparams fd = O ->
  TrampolineInput G [] sp target original ->
  ModeSetupEntered t off value initial original ->
  Entered G fd [] sp original target m d ->
  CheckerCallResult b G fd sp original target m d
    (State (callState (burned d) (afterCall b)) (checkPC b)).
Proof.
  intros Layout Room Arity Input Mode Entry.
  pose proof (mode_entered_fuel t off value initial G fd [] sp original target m d
    Mode Entry) as Fuel.
  assert (Positive : 0 < U (regs d R14)) by lia.
  assert (Stack : U (regs (burned d) RSP) = Z.of_nat (stackHigh G)).
  { rewrite burned_frame by discriminate.
    exact (@entered_stack_value G fd [] sp original target m d Layout Entry). }
  assert (Memory : MemRel G m (dmem (burned d))).
  { rewrite burned_memory. exact (entered_memory Entry). }
  destruct (@entry_call_push G m (burned d) (afterCall b) Layout Memory Stack Room)
    as [Pushed Bounds].
  constructor; cbn [pc machine].
  - reflexivity.
  - reflexivity.
  - exact Pushed.
  - exact Bounds.
  - apply zero_arity_incoming. exact Arity.
  - eapply caller_saved_call; [exact Input|exact Stack|exact Room|].
    apply burned_caller_saved. exact (entered_caller_saved Entry).
  - rewrite call_register, burned_frame by discriminate.
    exact (@entered_table_value G fd [] sp original target m d Layout Entry).
  - rewrite call_register by discriminate.
    rewrite burned_positive_value by exact Positive. rewrite Fuel. reflexivity.
  - apply call_return_word.
  - rewrite call_stack, (@call_sp_unsigned G (burned d)
      (@entry_call_room G (burned d) Stack Room)), Stack. reflexivity.
  - reflexivity.
Qed.

Theorem actual_checker_call_entered b t off value initial G fd sp original target m d :
  BytesAt (dmem d) (burnPC b) checkerCallBytes ->
  LayoutOk G -> (stackLow G + 8 <= stackHigh G)%nat -> AguaL.nparams fd = O ->
  TrampolineInput G [] sp target original ->
  ModeSetupEntered t off value initial original ->
  Entered G fd [] sp original target m d ->
  callRun b 3 (CheckerCallResult b G fd sp original target m d) (State d (burnPC b)).
Proof.
  intros Loaded Layout Room Arity Input Mode Entry.
  eapply actual_checker_call; [exact Loaded| | |].
  - rewrite (mode_entered_fuel t off value initial G fd [] sp original target m d Mode Entry). lia.
  - exact (entered_call_owned G fd [] sp original target m d Layout Room Entry).
  - exact (checker_call_fields b t off value initial G fd sp original target m d
      Layout Room Arity Input Mode Entry).
Qed.
End X64CheckerCallInput.
Print Assumptions X64CheckerCallInput.entered_call_owned.
Print Assumptions X64CheckerCallInput.mode_entered_fuel.
Print Assumptions X64CheckerCallInput.actual_checker_call_entered.
