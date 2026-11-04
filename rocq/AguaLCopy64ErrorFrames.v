(** Both Copy64 range errors retain a scratch-only register frame and unchanged memory. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64RegisterExit AguaL AguaLCompilerLeaf
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLCompileContext AguaLAllocationFacts
  AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLWordPointer AguaLBulkWordSetup AguaLBulkWordErrorFrames
  AguaLCopyWordPointers AguaLCopy64Command.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64RegisterExit AguaLCompilerLeaf
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLCompileContext AguaLAllocationFacts
  AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLWordPointer AguaLBulkWordSetup AguaLBulkWordErrorFrames
  AguaLCopyWordPointers AguaLCopy64Command.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
From ConLeche Require Import AguaLCopy64Errors.
Import AguaLCopy64Errors.
Module AguaLCopy64ErrorFrames.
Lemma word_inputs_error_frame c w l r a i n d selected index count : AllocationGood c -> scratch r ->
  WordSetupInputs c w l d a i n selected index count ->
  Z.of_nat (List.length (AguaL.words (AguaL.heap l) selected))<U index+U count ->
  RegExits (wordSetup c r a i n) "ca_error"%string (pointerRegs r) d.
Proof. intros Good Scratch P Bound; destruct P; eapply wordSetup_error_frame; eauto. Qed.
Theorem copy64Code_error_frame c path w l da di sa si n d ad ai asrc aj count : AllocationGood c ->
  WordSetupInputs c w l d sa si n asrc aj count -> WordSetupInputs c w l d da di n ad ai count ->
  (Z.of_nat (List.length (AguaL.words (AguaL.heap l) asrc))<U aj+U count \/
   Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) ->
  RegExits (copy64Code c path da di sa si n) "ca_error"%string scratch d.
Proof.
  intros Good Source Dest Bad; rewrite copy64_factor; unfold copyWordPointers; rewrite <-app_assoc.
  destruct (Z_le_gt_dec (U aj+U count) (Z.of_nat (List.length (AguaL.words (AguaL.heap l) asrc)))) as [Fits|Fails].
  - assert (DestBad : Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) by lia.
    eapply reg_exits_prefix; [apply (@word_setup_pre_correct c w l RCX sa si n d asrc aj count);
      [exact Good|unfold scratch; auto|discriminate|apply word_inputs_bound; assumption]|].
    intros mid Pointer; split; [eapply rf_weaken with (A:=pointerRegs RCX); [apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame Pointer)]|]. apply reg_exits_suffix; eapply reg_exits_weaken with (A:=pointerRegs RDX); [apply pointer_regs_scratch; unfold scratch; auto|]. apply (@word_inputs_error_frame c w l RDX da di n mid ad ai count);
      [exact Good|unfold scratch; auto| |exact DestBad].
    eapply word_inputs_frame with (A:=pointerRegs RCX); [exact Good|apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame Pointer)|exact Dest].
  - apply reg_exits_suffix; eapply reg_exits_weaken with (A:=pointerRegs RCX); [apply pointer_regs_scratch; unfold scratch; auto|]. apply (@word_inputs_error_frame c w l RCX sa si n d asrc aj count); [exact Good|unfold scratch; auto|exact Source|lia].
Qed.
Print Assumptions copy64Code_error_frame.
End AguaLCopy64ErrorFrames.
