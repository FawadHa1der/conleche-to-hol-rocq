(** Complete copy8w range-error paths, with actual byte-source setup
    before the destination word-array check. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64ExitHoare AguaL AguaLHeapView AguaLRomRead AguaLAllocationFacts
  AguaLCompileBlocks AguaLWordPointer AguaLBulkWordSetup AguaLCopy64Errors AguaLCopyMixedPointers AguaLBulkByteSetup AguaLBulkByteErrors AguaLCopy8wCommand.
Import ListNotations X64Words X64 X64Frames X64ExitHoare AguaLHeapView AguaLRomRead AguaLAllocationFacts
  AguaLCompileBlocks AguaLWordPointer AguaLBulkWordSetup AguaLCopy64Errors AguaLCopyMixedPointers AguaLBulkByteSetup AguaLBulkByteErrors AguaLCopy8wCommand.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCopy8wErrors.
Theorem copy8wCode_error c path w l da di s si n d ad ai aj count : AllocationGood c ->
  ByteSetupInputs c w l d s si n aj count -> WordSetupInputs c w l d da di n ad ai count ->
  (sourceLength l s<U aj+U count \/ Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) ->
  Exits (copy8wCode c path da di s si n) "ca_error"%string (fun t=>t=d).
Proof.
  intros Good Source Dest Bad; rewrite copy8w_factor; unfold copyMixedPointers; rewrite <-app_assoc.
  destruct (Z_le_gt_dec (U aj+U count) (sourceLength l s)) as [Fits|Fails].
  - assert (DestBad : Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) by lia.
    eapply exits_prefix; [exact (@byteSetup_correct c w l s si n d aj count Good Source Fits)|].
    intros mid Pointer; apply exits_suffix; apply (@word_inputs_error c w l RDX da di n mid ad ai count);
      [exact Good|unfold scratch; auto| |exact DestBad].
    eapply word_inputs_frame with (A:=pointerRegs RCX); [exact Good|apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame Pointer)|exact Dest].
  - apply exits_suffix; apply (@byteSetup_error c w l s si n d aj count); [exact Good|exact Source|lia].
Qed.
Print Assumptions copy8wCode_error.
End AguaLCopy8wErrors.
