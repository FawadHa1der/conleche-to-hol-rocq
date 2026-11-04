(** Complete copy8w range-error paths, with actual byte-source setup
    before the destination word-array check. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64RegisterExit AguaL AguaLHeapView AguaLRomRead AguaLAllocationFacts
  AguaLCompileBlocks AguaLWordPointer AguaLBulkWordSetup AguaLCopy64Errors AguaLCopy64ErrorFrames AguaLCopyMixedPointers AguaLBulkByteSetup AguaLBulkByteErrorFrames AguaLCopy8wCommand.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64RegisterExit AguaLHeapView AguaLRomRead AguaLAllocationFacts
  AguaLCompileBlocks AguaLWordPointer AguaLBulkWordSetup AguaLCopy64Errors AguaLCopy64ErrorFrames AguaLCopyMixedPointers AguaLBulkByteSetup AguaLBulkByteErrorFrames AguaLCopy8wCommand.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCopy8wErrorFrames.
Theorem copy8wCode_error_frame c path w l da di s si n d ad ai aj count : AllocationGood c ->
  ByteSetupInputs c w l d s si n aj count -> WordSetupInputs c w l d da di n ad ai count ->
  (sourceLength l s<U aj+U count \/ Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) ->
  RegExits (copy8wCode c path da di s si n) "ca_error"%string scratch d.
Proof.
  intros Good Source Dest Bad; rewrite copy8w_factor; unfold copyMixedPointers; rewrite <-app_assoc.
  destruct (Z_le_gt_dec (U aj+U count) (sourceLength l s)) as [Fits|Fails].
  - assert (DestBad : Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) by lia.
    eapply reg_exits_prefix; [exact (@byteSetup_correct c w l s si n d aj count Good Source Fits)|].
    intros mid Pointer; split; [eapply rf_weaken with (A:=pointerRegs RCX); [apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame Pointer)]|]. apply reg_exits_suffix; eapply reg_exits_weaken with (A:=pointerRegs RDX); [apply pointer_regs_scratch; unfold scratch; auto|]. apply (@word_inputs_error_frame c w l RDX da di n mid ad ai count);
      [exact Good|unfold scratch; auto| |exact DestBad].
    eapply word_inputs_frame with (A:=pointerRegs RCX); [exact Good|apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame Pointer)|exact Dest].
  - apply reg_exits_suffix; eapply reg_exits_weaken with (A:=oneReg RAX); [intros q Eq; unfold oneReg in Eq; subst q; unfold scratch; auto|]. apply (@byteSetup_error_frame c w l s si n d aj count); [exact Good|exact Source|lia].
Qed.
Print Assumptions copy8wCode_error_frame.
End AguaLCopy8wErrorFrames.
