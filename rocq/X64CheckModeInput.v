(** Model inputs for the fourteen-instruction mode-3 path recorded in
    x64-prologue-v4/mode-bytes.json, checker.s lines 49887--49909. The word at
    R15+8 is the stack limit, R15+42976 is MODE (global 8), and R14 is the
    remaining ABI fuel. All four path premises follow from the actual
    dispatch result; this module neither assumes nor executes the path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLCompilerLeaf
  AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiLayout AguaLAbiInitialHeap X64CheckerSetup X64CheckerCallInput
  X64CheckerDispatch AguaCheckerTable AguaCheckerInlinedPart005.
Import ListNotations X64Words X64 AguaLTable AguaLCompilerLeaf AguaLHeapView
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLAbiLayout
  AguaLAbiInitialHeap X64CheckerSetup X64CheckerCallInput X64CheckerDispatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckModeInput.
Local Opaque Nat.pow abiSlot abiStack abiNeed abiFuelM checkerTable initialHeap.

Record Mode3Input (d : data) (limit : word) : Prop := {
  mode3_limit : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit);
  mode3_room : U limit + 16 <= U (regs d RSP);
  mode3_value : load 8 (dmem d) (addr d (slot R15 42976)) = Some 3;
  mode3_fuel : 0 < U (regs d R14)
}.

Lemma abi_stack_span t base ip ni pp np :
  Z.of_nat (stackHigh (abiLayout t base ip ni pp np)) -
    Z.of_nat (stackLow (abiLayout t base ip ni pp np)) = 1073741824.
Proof.
  change (Z.of_nat (base + abiSlot + abiStack) - Z.of_nat (base + abiSlot) = 1073741824).
  rewrite Nat2Z.inj_add, abi_stack_value. lia.
Qed.

(** The exact RSP supplied by CALL is stackHigh-8. Its word range and the
    ABI's one-GiB stack imply a nonwrapping limit and 1 GiB-8 free bytes;
    no separate stack-space assumption is needed. *)
Theorem checker_mode_inputs b fd sp ready target before final base ip pp input pins :
  CheckerCallResult b
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    fd sp ready target (AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3))
    before final ->
  let limit := address (stackLow
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))) in
  Mode3Input (machine final) limit /\
  U (sub (regs (machine final) RSP) limit) = 1073741816 /\
  U (regs (machine final) R14) = 4611686018427387901.
Proof.
  intros Call. cbn zeta.
  destruct Call as [At Exact Memory Bounds Incoming Saved Table Fuel Return Stack Vectors].
  set (G := abiLayout checkerTable base ip (List.length input) pp (List.length pins)) in *.
  pose proof (abi_stack_span checkerTable base ip (List.length input) pp (List.length pins)) as Span.
  change (Z.of_nat (stackHigh G) - Z.of_nat (stackLow G) = 1073741824) in Span.
  assert (Limit : U (address (stackLow G)) = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (U_range (regs (machine final) RSP)). lia. }
  assert (Space : U (regs (machine final) RSP) - U (address (stackLow G)) = 1073741816).
  { rewrite Stack, Limit. lia. }
  assert (LimitRead : load 8 (dmem (machine final))
      (addr (machine final) (slot R15 8)) = Some (U (address (stackLow G)))).
  { change (load 8 (dmem (machine final)) (descriptor (machine final) 8) =
      Some (U (address (stackLow G)))).
    rewrite (@descriptor_table_cell G (machine final) 8 Table). exact (mem_limit Memory). }
  assert (ModeRead : load 8 (dmem (machine final))
      (addr (machine final) (slot R15 42976)) = Some 3).
  { assert (Offset : globOff (layoutTable G) 8 = 42976) by exact checker_mode_offset.
    assert (Global : (8 < ng (layoutTable G))%nat) by exact checker_mode_valid.
    change (load 8 (dmem (machine final)) (descriptor (machine final) 42976) = Some 3).
    rewrite <- Offset, (@descriptor_table_cell G (machine final)) by exact Table.
    unfold tableCell. rewrite <- global_offset.
    change (load 8 (dmem (machine final)) (address (globalAddress G 8)) = Some (U (W 3))).
    exact (mem_global Memory Global). }
  split.
  - constructor; [exact LimitRead|lia|exact ModeRead|rewrite Fuel; lia].
  - split; [rewrite sub_unsigned, Space; reflexivity|exact Fuel].
Qed.

(** Specialize directly to the final predicate of checker_driver_to_check.
    The internal return destination and the source mode heap are retained
    exactly as supplied by that theorem. *)
Theorem dispatched_mode_inputs b sp ready before final base ip pp input pins :
  Dispatched b
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    sp ready (AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3)) before final ->
  let limit := address (stackLow
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins))) in
  Mode3Input (machine final) limit /\
  U (sub (regs (machine final) RSP) limit) = 1073741816 /\
  U (regs (machine final) R14) = 4611686018427387901.
Proof.
  intros [Call _].
  exact (checker_mode_inputs b AguaCheckerInlinedFn0173 sp ready _ before final
    base ip pp input pins Call).
Qed.
End X64CheckModeInput.
Print Assumptions X64CheckModeInput.checker_mode_inputs.
Print Assumptions X64CheckModeInput.dispatched_mode_inputs.
