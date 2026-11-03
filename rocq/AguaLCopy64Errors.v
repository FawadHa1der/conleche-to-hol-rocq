(** Actual copy64 errors from either array range. The source descriptor is
    checked first in the emitted program, and no data stores precede either
    failing range check. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaL AguaLCompilerLeaf
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLCompileContext AguaLAllocationFacts
  AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLWordPointer AguaLBulkWordSetup AguaLBulkWordErrors
  AguaLCopyWordPointers AguaLCopy64Command.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaLCompilerLeaf
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLCompileContext AguaLAllocationFacts
  AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLWordPointer AguaLBulkWordSetup AguaLBulkWordErrors
  AguaLCopyWordPointers AguaLCopy64Command.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCopy64Errors.
Record WordSetupInputs c w l d a i n selected index count : Prop := {
  wsi_warr : WarrInput c a d selected;
  wsi_layout : TierLayout (exprContext c) (warrArray a);
  wsi_array : WordFacts (exprContext c) w l d selected;
  wsi_index_wf : isBlockOperand i=true;
  wsi_index : Ready (leafContext (exprContext c)) i d index;
  wsi_count_wf : isBlockOperand n=true;
  wsi_count : Ready (leafContext (exprContext c)) n d count
}.
Lemma word_inputs_bound c w l d a i n selected index count : WordSetupInputs c w l d a i n selected index count ->
  U index+U count<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) selected)) -> WordSetupPre c w l d a i n selected index count.
Proof. intros P Bound; destruct P; constructor; assumption. Qed.
Lemma word_inputs_frame c w l d t a i n selected index count A : AllocationGood c ->
  (forall r,A r->scratch r) -> RegFrame A d t -> WordSetupInputs c w l d a i n selected index count ->
  WordSetupInputs c w l t a i n selected index count.
Proof.
  intros Good Sub Frame P; constructor.
  - eapply warr_input_frame; [exact Good|exact Sub|exact Frame|exact (wsi_warr P)].
  - exact (wsi_layout P).
  - eapply wordFacts_regFrame; [exact Frame| |exact (wsi_array P)].
    intro In; specialize (Sub _ In); unfold scratch in Sub; intuition discriminate.
  - exact (wsi_index_wf P).
  - eapply block_ready_frame; [exact Good|exact (wsi_index_wf P)|exact Sub|exact Frame|exact (wsi_index P)].
  - exact (wsi_count_wf P).
  - eapply block_ready_frame; [exact Good|exact (wsi_count_wf P)|exact Sub|exact Frame|exact (wsi_count P)].
Qed.
Lemma word_inputs_error c w l r a i n d selected index count : AllocationGood c -> scratch r ->
  WordSetupInputs c w l d a i n selected index count ->
  Z.of_nat (List.length (AguaL.words (AguaL.heap l) selected))<U index+U count ->
  Exits (wordSetup c r a i n) "ca_error"%string (fun t=>t=d).
Proof. intros Good Scratch P Bound; destruct P; eapply wordSetup_error; eauto. Qed.
Theorem copy64Code_error c path w l da di sa si n d ad ai asrc aj count : AllocationGood c ->
  WordSetupInputs c w l d sa si n asrc aj count -> WordSetupInputs c w l d da di n ad ai count ->
  (Z.of_nat (List.length (AguaL.words (AguaL.heap l) asrc))<U aj+U count \/
   Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) ->
  Exits (copy64Code c path da di sa si n) "ca_error"%string (fun t=>t=d).
Proof.
  intros Good Source Dest Bad; rewrite copy64_factor; unfold copyWordPointers; rewrite <-app_assoc.
  destruct (Z_le_gt_dec (U aj+U count) (Z.of_nat (List.length (AguaL.words (AguaL.heap l) asrc)))) as [Fits|Fails].
  - assert (DestBad : Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))<U ai+U count) by lia.
    eapply exits_prefix; [apply (@word_setup_pre_correct c w l RCX sa si n d asrc aj count);
      [exact Good|unfold scratch; auto|discriminate|apply word_inputs_bound; assumption]|].
    intros mid Pointer; apply exits_suffix; apply (@word_inputs_error c w l RDX da di n mid ad ai count);
      [exact Good|unfold scratch; auto| |exact DestBad].
    eapply word_inputs_frame with (A:=pointerRegs RCX); [exact Good|apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame Pointer)|exact Dest].
  - apply exits_suffix; apply (@word_inputs_error c w l RCX sa si n d asrc aj count); [exact Good|unfold scratch; auto|exact Source|lia].
Qed.
Print Assumptions copy64Code_error.
End AguaLCopy64Errors.
