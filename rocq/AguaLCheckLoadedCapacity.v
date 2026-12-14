(** The inlined cap_check is exactly the source guard chain, including the
    distinguished 256-word table array and all five final guards. Compute
    only binary sizes. No execution of a guard or recursive call is assumed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 AguaL AguaLStage AguaLCapacityWords
  AguaLCapacity AguaLCapacityStage AguaLCapacityLoader AguaLAbiLayout
  AguaLAbiBinaryValues AguaLAbiInitialHeap AguaLModeDispatch AguaLCheckModeProgram
  AguaCheckerTable AguaCheckerAbi AguaCheckerCapacityStage AguaCheckerInlinedPart004
  AguaCheckerInlinedProgram X64CheckModeEntry.
Import ListNotations X64Words AguaL AguaLStage AguaLCapacityWords AguaLCapacity
  AguaLCapacityStage AguaLCapacityLoader AguaLAbiLayout AguaLAbiBinaryValues
  AguaLAbiInitialHeap AguaLModeDispatch AguaLCheckModeProgram X64CheckModeEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedCapacity.

Theorem inlined_capacity_definition :
  AguaCheckerInlinedFn0143 = capacityFunction checkerCapacitySlots.
Proof. reflexivity. Qed.

Definition binaryLength a := W (abiSizeZ checkerTable a).
Definition passes slot :=
  negb (capacityWordTest (capacityCons slot) (binaryLength (capacityArray slot))).

Lemma slots_pass : forallb passes checkerCapacitySlots = true.
Proof. vm_compute. reflexivity. Qed.
Lemma final_lengths :
  binaryLength (tier0 1) = W 256 /\ binaryLength (tier0 67) = W 4294967296 /\
  binaryLength (tier0 68) = W 4294967296 /\ binaryLength (tier0 0) = W 4294967296 /\
  binaryLength (Tiered 0 true) = W 4294967296.
Proof. vm_compute; repeat split; reflexivity. Qed.

Local Opaque Nat.pow abiWords abiSlot abiStack abiSz checkerTable checkerCapacitySlots
  AguaCheckerInlinedFn0143 AguaCheckerInlinedProgram.
Definition loaded input pins := setGlobal (initialHeap checkerTable input pins) 8 (W 3).

Lemma length_loaded input pins a : len64 (loaded input pins) a = binaryLength a.
Proof.
  change (W (Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable a)))) = binaryLength a).
  unfold binaryLength. now rewrite repeat_length, abi_size_binary.
Qed.

Local Opaque len64 binaryLength loaded.
Lemma pass_all input pins ls :
  Forall (fun c => evalC c (State (loaded input pins) ls) = Ok false)
    (map capacityCondition checkerCapacitySlots ++ capacityTailConditions).
Proof.
  apply Forall_app. split.
  - apply Forall_forall. intros c Member. apply in_map_iff in Member.
    destruct Member as [slot [Eq InSlots]]. subst c.
    rewrite capacity_condition_eval. cbn [heap]. rewrite length_loaded.
    pose proof slots_pass as Pass.
    apply forallb_forall with (x:=slot) in Pass; [|exact InSlots].
    unfold passes in Pass. apply negb_true_iff in Pass. now rewrite Pass.
  - destruct final_lengths as [Ctl [Heads [Data [Left Right]]]].
    unfold capacityTailConditions.
    apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons;
      [|apply Forall_cons; [|apply Forall_cons; [|constructor]]]]].
    all: cbn [evalC evalE bind evalCmp heap].
    all: try rewrite capacity_tier_one.
    all: rewrite length_loaded; first [rewrite Ctl|rewrite Heads|rewrite Data|rewrite Left|rewrite Right];
      reflexivity.
Qed.

Theorem capacity_loaded_body p k input pins ls :
  step p k (body AguaCheckerInlinedFn0143) (State (loaded input pins) ls) =
    Ok (Returned [W 0],State (loaded input pins) ls).
Proof.
  rewrite inlined_capacity_definition.
  cbn [capacityFunction body]. unfold capacityBody.
  rewrite guards_pass by apply pass_all. reflexivity.
Qed.

Theorem run_loaded_capacity input pins fuel :
  run AguaCheckerInlinedProgram (Datatypes.S fuel) "cap_check" [] (loaded input pins) =
  Ok ([W 0],loaded input pins).
Proof.
  rewrite run_cap_check. cbn [exec].
  rewrite capacity_loaded_body. reflexivity.
Qed.

Local Transparent loaded.
Theorem loaded_capacities input pins :
  CapacitiesN checkerCapacitySlots (loaded input pins).
Proof.
  pose proof (capacity_loaded_body AguaCheckerInlinedProgram
    (exec AguaCheckerInlinedProgram 0) input pins (localsInit [])) as Body.
  rewrite inlined_capacity_definition in Body. cbn [capacityFunction body] in Body.
  apply capacity_body_success in Body. destruct Body as [_ [_ Bounds]].
  apply capacities_natural; [exact checker_capacity_tail_included| |exact Bounds].
  unfold loaded. apply mode_initial_capacity_fit. exact checker_abi_table_valid.
Qed.

(** At the physical branch endpoint, the source checker's first nested
    call has executed successfully for every source fuel of at least three.
    The remaining statement still runs at the check_a caller depth. *)
Theorem after_capacity b G sp ready input pins d s k :
  AtCheckA b G sp ready (loaded input pins) d s ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) =
    mapResult firstResult
      (bodyResult (exec AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k)) checkARest
        (setLoc (State (loaded input pins) (localsInit [X64.regs (X64.machine s) X64.RDI])) 2 (W 0)))).
Proof.
  intro At. rewrite (at_check_a_run b G sp ready _ d s _ At).
  rewrite run_loaded_capacity. reflexivity.
Qed.
End AguaLCheckLoadedCapacity.
Print Assumptions AguaLCheckLoadedCapacity.run_loaded_capacity.
Print Assumptions AguaLCheckLoadedCapacity.loaded_capacities.
Print Assumptions AguaLCheckLoadedCapacity.after_capacity.
