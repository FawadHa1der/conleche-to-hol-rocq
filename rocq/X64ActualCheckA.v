(** Apply the existing physical program theorem at the actual
    ca_f_check_a selected by mode 3. At R14 = 2^62-4 the smallest
    sufficient fuel is pred abiFuelM. The endpoint preserves the
    caller and retains the loaded image even on resource exits. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64InternalCompiler X64CheckerInternal X64CheckerCallBytes X64CheckModeBytes
  X64CheckModeRun X64CheckModeEntry X64CheckACapInput
  AguaLCompileContext AguaLFunctionAllocation AguaLCompileFunction
  AguaLFunctionTrees AguaLCompileProgram AguaLTable AguaLCompilerWF
  AguaLMinimumTableCheck AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLPhysicalReturn AguaLNoCallFunctionComplete
  AguaLStatementPost AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode
  AguaLCheckLoadedCapacity AguaLCheckModeProgram
  AguaL X64Artifact AguaCheckerTable AguaCheckerWF AguaCheckerArtifactLink
  AguaCheckerInlineProgram AguaCheckerSourceProgram
  AguaCheckerInlinedProgram AguaCheckerInlinedPart005.
Import ListNotations X64Words X64 X64Parse X64Layout X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64InternalCompiler X64CheckerInternal X64CheckerCallBytes X64CheckModeBytes
  X64CheckModeRun X64CheckModeEntry X64CheckACapInput
  AguaLCompileContext AguaLFunctionAllocation AguaLCompileFunction
  AguaLFunctionTrees AguaLCompileProgram AguaLTable AguaLCompilerWF
  AguaLMinimumTableCheck AguaLWFCalleeEntry AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLPhysicalReturn AguaLNoCallFunctionComplete
  AguaLStatementPost AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode
  AguaLCheckLoadedCapacity AguaLCheckModeProgram.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ActualCheckA.
Local Opaque Nat.pow abiFuelM checkerTable checkerFile AguaCheckerInlinedProgram
  AguaL.run loaded.

Definition innerFuel := Nat.pred abiFuelM.
Lemma inner_succ : Datatypes.S innerFuel = abiFuelM.
Proof.
  unfold innerFuel. apply Nat.succ_pred. intro Empty.
  pose proof abi_fuel_binary as Positive. rewrite Empty in Positive.
  change (0 = 4611686018427387902) in Positive. discriminate.
Qed.
Lemma inner_binary : Z.of_nat innerFuel = 4611686018427387901.
Proof.
  pose proof abi_fuel_binary as Size. change (Z.of_nat abiFuelM = 4611686018427387902) in Size.
  rewrite <- inner_succ, Nat2Z.inj_succ in Size. lia.
Qed.

Lemma entry_label b : checkerLabel b (functionLabel "check_a") = checkAPC b.
Proof.
  refine (indexed_pc "ca_f_check_a" 343931 b _ _).
  - vm_compute. reflexivity.
  - intro Equal. apply (f_equal U) in Equal. rewrite !U_W in Equal. discriminate.
Qed.

Lemma check_frame_size : functionFrame AguaCheckerInlinedFn0174 = 7%nat.
Proof. vm_compute. reflexivity. Qed.
Definition actualContext G := checkerContext G "check_a" AguaCheckerInlinedFn0174.
Lemma check_result_rax G vs d :
  ResultOut (actualContext G) vs d -> regs d RAX = hd (W 0) vs.
Proof.
  intros [_ Out].
  assert (One : (0 < resultCount (actualContext G))%nat).
  { change (0 < 1)%nat. lia. }
  specialize (Out O One). destruct vs; exact Out.
Qed.

Local Opaque innerFuel AguaCheckerInlinedFn0174.
Definition checkedBody input pins :=
  AguaL.run AguaCheckerInlinedProgram innerFuel "check_a" [W 0] (loaded input pins).
Definition BodyExit b G input pins a s :=
  LoadedImage (checkerImage b) (dmem (machine s)) /\
  InternalExit G (actualContext G) (machine a) (afterCall b)
    (W (b + 1763547)) (W (b + 1763554)) (exhaustedPC b) (checkedBody input pins) s.

Lemma entry_space b G sp ready m before a :
  LayoutOk G -> AtCheckA b G sp ready m before a ->
  UncheckedSpace G (actualContext G) checkerStacks "check_a" AguaCheckerInlinedFn0174 (machine a).
Proof.
  intros Layout Entry _ _. rewrite check_frame_size, (cap_distance b G sp ready m before a Layout Entry).
  change (56 <= 1073741816). lia.
Qed.

Theorem actual_call b G sp ready input pins before a :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  LoadedImage (checkerImage b) (dmem (machine a)) -> LayoutApart (checkerImage b) G ->
  AtCheckA b G sp ready (loaded input pins) before a ->
  exists limit, forall mid, exists k s tail,
    (k <= limit)%nat /\
    drive numericExecute k a mid = Some (s,tail) /\
    BodyExit b G input pins a s.
Proof.
  intros Low High Layout Table Loaded Apart Entry.
  destruct (checker_host b Low High) as [h [Labels Encoding]].
  destruct checker_compiled_program_segment as [site Code].
  assert (WF : programWF (layoutTable G) AguaCheckerInlinedProgram = true).
  { rewrite Table. exact checker_program_wf. }
  assert (Minimum : minimumTableCheck (layoutTable G) = true).
  { rewrite Table. exact checker_minimum_valid. }
  rewrite <- Table in Code.
  pose proof (entry_space _ _ _ _ _ _ _ Layout Entry) as Room.
  destruct Entry as [Mode _ Incoming _ Heap _ Bounds Base Return _ Fuel].
  assert (Budget : U (regs (machine a) R14) < Z.of_nat innerFuel).
  { rewrite Fuel, inner_binary. lia. }
  assert (Count : List.length [W 0] = AguaL.nparams AguaCheckerInlinedFn0174).
  { symmetry. exact check_a_arity. }
  assert (Short : (AguaL.nparams AguaCheckerInlinedFn0174 <= List.length argRegs)%nat).
  { rewrite check_a_arity. change (1 <= 6)%nat. lia. }
  assert (At : labels (hostExecutable h) (functionLabel "check_a") = pc a).
  { rewrite Labels, entry_label. symmetry. exact (@mode3_target _ _ _ _ Mode). }
  pose proof (physical_internal_call (code checkerFile) h G AguaCheckerInlinedProgram
    "check" site innerFuel "check_a" AguaCheckerInlinedFn0174 (loaded input pins)
    (machine a) [W 0] (afterCall b) (checkerImage b) (W (b+1763547)) (W (b+1763554))
    (exhaustedPC b) (checkedBody input pins) Layout WF Code check_a_lookup Minimum
    (@run_ref_refl _ (checkedBody input pins))
    ltac:(rewrite Labels; exact (error_pc b)) ltac:(rewrite Labels; exact (abort_pc b))
    ltac:(rewrite Labels; exact (exhausted_pc b))
    Encoding Loaded Apart Heap Base Bounds Count Short Incoming Room Budget Return) as Numeric.
  rewrite At in Numeric. destruct a as [d p]. exact Numeric.
Qed.

Theorem call_frame b G input pins a s :
  FrameBounds G (machine a) 0 ->
  BodyExit b G input pins a s ->
  GPost G (stackHigh G) (machine a) (machine s).
Proof.
  intros [_ Top] [_ [[_ [Post _]]|[Post _]]].
  - refine (@gpost_mono G (frameTop (machine a) 0) (stackHigh G)
      (machine a) (machine s) _ ltac:(lia)).
    constructor; [exact (tp_caller Post)|exact (tp_memory Post)].
  - exact (@gpost_mono G (frameTop (machine a) 0) (stackHigh G)
      (machine a) (machine s) Post ltac:(lia)).
Qed.
End X64ActualCheckA.
