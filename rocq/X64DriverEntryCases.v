(** Both outcomes of the unsigned region-size guard in the same
    current-memory driver execution. The declining path only reads the
    caller word. The other path ends at the first callee's entry. *)
From Stdlib Require Import Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Abi X64DeclineBytes
  X64DeclineUnified X64DriverEntryBytes.
Import X64Words X64 X64Abi X64DeclineBytes X64DeclineUnified X64DriverEntryBytes.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64DriverEntryCases.

Theorem actual_driver_entry_cases b d :
  ImageFits b -> CodeImage b (dmem d) ->
  if U (regs d R9) <? driverNeed then
    forall ra, load 8 (dmem d) (regs d RSP) = Some ra ->
      steps b 6
        (fun final => DeclineResult d ra final /\ CodeImage b (dmem (machine final)))
        (State d (imagePC b 0))
  else
    forall target, EntryMemory b d target ->
      steps b 11 (FirstCallResult b d target) (State d (imagePC b 0)).
Proof.
  intros Fits Loaded. destruct (U (regs d R9) <? driverNeed) eqn:Small.
  - apply Z.ltb_lt in Small. intros ra Return.
    set (Q := fun final => DeclineResult d ra final /\ CodeImage b (dmem (machine final))).
    eapply instruction_step with (op := Mov64 (Reg RAX) (Imm driverNeed))
      (next := imagePC b 10).
    { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
    cbn [interp readOp]. rewrite writeReg64. cbn [All].
    eapply instruction_step with (op := Cmp (Reg R9) (RM (Reg RAX)))
      (next := imagePC b 13).
    { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
    cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
    change (steps b 4 Q (State (compared d) (imagePC b 13))).
    eapply instruction_step; [apply fetch_guard_branch; [exact Fits|exact Loaded]|].
    cbn [interp]. rewrite compared_below by exact Small.
    change (steps b 3 Q (State (compared d) (imagePC b 125))).
    eapply instruction_step with (op := Mov64 (Reg RAX) (Imm 0))
      (next := imagePC b 132).
    { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
    cbn [interp readOp]. rewrite writeReg64. cbn [All].
    eapply instruction_step with (op := Mov64 (Reg RDX) (Imm 1))
      (next := imagePC b 139).
    { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
    cbn [interp readOp]. rewrite writeReg64.
    change (steps b 1 Q (State (declined d) (imagePC b 139))).
    eapply instruction_step with (op := Ret) (next := imagePC b 140).
    { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
    cbn [interp]. apply readMem_wp. exists ra. split; [exact Return|].
    change (Q (State (returned d) (W ra))).
    unfold Q. split; [apply returned_result|exact Loaded].
  - apply Z.ltb_ge in Small. intros target Frame.
    exact (@actual_driver_enters_first_call b d target Fits Loaded Small Frame).
Qed.
Print Assumptions actual_driver_entry_cases.
End X64DriverEntryCases.
